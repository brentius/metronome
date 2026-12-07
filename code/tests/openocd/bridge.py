"""Wire-level, single-connection OpenOCD remote_bitbang adapter."""
from __future__ import annotations

import csv
import socket

COMMAND_CYCLES = 32
TCK, TMS, TDI = 1, 2, 4  # uio_in pins P0, P1, P2


def listen():
    server = socket.socket()
    try:
        server.bind(('127.0.0.1', 0))
        server.listen(1)
        server.settimeout(10)
    except OSError:
        server.close()
        raise
    return server


class RemoteBitbang:
    """Translate adapter bytes into pin levels. tick(uio, n) returns one TDO sample per cycle."""

    def __init__(self, tick, tdo=0):
        self.tick = tick
        self.pins = 0
        self.tdo = tdo
        self.cycles = 0
        self.last_fall = None
        self.tdo_edges = []

    def drive(self, pins):
        if self.pins & TCK and not pins & TCK:
            self.last_fall = self.cycles
        self.pins = pins
        for bit in self.tick(pins, COMMAND_CYCLES):
            if bit != self.tdo:
                delay = None if self.last_fall is None else self.cycles - self.last_fall
                self.tdo_edges.append((self.cycles, int(bool(pins & TCK)), delay, bit))
                self.tdo = bit
            self.cycles += 1

    def serve(self, peer, trace):
        peer.settimeout(10)
        peer.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        rows = csv.writer(trace)
        rows.writerow(('cmd', 'cycle_start', 'cycle_end', 'tck', 'tms', 'tdi', 'tdo', 'reply'))
        while chunk := peer.recv(4096):
            replies = bytearray()
            quit_requested = False
            for byte in chunk:
                cmd = chr(byte)
                start = self.cycles
                reply = ''
                if '0' <= cmd <= '7':
                    bits = byte - ord('0')
                    pins = ((bits >> 2) & 1) * TCK | ((bits >> 1) & 1) * TMS | (bits & 1) * TDI
                    self.drive(pins)
                elif cmd == 'R':
                    reply = str(self.tdo)
                    replies.extend(reply.encode('ascii'))
                elif cmd in 'tu':
                    # This wiring has no TRST pad. Clock TMS high five times on TRST assertion.
                    for _ in range(5):
                        self.drive(TMS)
                        self.drive(TCK | TMS)
                    self.drive(TMS)
                elif cmd == 'Q':
                    quit_requested = True
                elif cmd not in 'rsBb':  # reset release, unwired SRST, and blink
                    raise ValueError(f'unsupported remote_bitbang byte {byte:#04x}')
                rows.writerow((cmd, start, self.cycles, int(bool(self.pins & TCK)),
                               int(bool(self.pins & TMS)), int(bool(self.pins & TDI)), self.tdo, reply))
                if quit_requested:
                    break
            if replies:
                peer.sendall(replies)
            if quit_requested:
                return 'Q'
        return 'EOF'
