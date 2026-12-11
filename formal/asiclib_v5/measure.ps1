# Run a command, timing it and sampling the working set of the Lean / C toolchain
# processes it spawns (lean, lake, clang, leanc, ld) once per second.
#   powershell -File measure.ps1 -Log <log> -Exe <exe> -CmdLine "<args>"
param(
  [Parameter(Mandatory = $true)] [string] $Log,
  [Parameter(Mandatory = $true)] [string] $Exe,
  [string] $CmdLine = ""
)
$env:PATH = "$env:USERPROFILE\tools\oss-cad-suite\bin;$env:USERPROFILE\tools\oss-cad-suite\lib;$env:USERPROFILE\.elan\bin;$env:PATH"
$names = @('lean', 'lake', 'clang', 'leanc', 'ld', 'ld.lld')
$out = "$Log.out"
$err = "$Log.err"
$sw = [System.Diagnostics.Stopwatch]::StartNew()
$p = Start-Process -FilePath $Exe -ArgumentList $CmdLine -NoNewWindow -PassThru `
  -RedirectStandardOutput $out -RedirectStandardError $err
$null = $p.Handle  # cache the handle so ExitCode is available after exit
$peakLean = 0; $peakTotal = 0; $peakName = ''
while (-not $p.HasExited) {
  $procs = Get-Process -ErrorAction SilentlyContinue | Where-Object { $names -contains $_.ProcessName }
  $total = 0
  foreach ($q in $procs) {
    $total += $q.WorkingSet64
    if ($q.WorkingSet64 -gt $peakLean) { $peakLean = $q.WorkingSet64; $peakName = $q.ProcessName }
  }
  if ($total -gt $peakTotal) { $peakTotal = $total }
  Start-Sleep -Milliseconds 1000
}
$p.WaitForExit()
$sw.Stop()
$summary = @(
  "command=$Exe $CmdLine",
  "exit=$($p.ExitCode)",
  ("wall_seconds={0:N3}" -f $sw.Elapsed.TotalSeconds),
  ("peak_single_process_working_set_MiB={0:N1} ({1})" -f ($peakLean / 1MB), $peakName),
  ("peak_sum_toolchain_working_set_MiB={0:N1}" -f ($peakTotal / 1MB)),
  "sampling=1 s Get-Process WorkingSet64 over $($names -join ',')"
)
$summary | Set-Content -Encoding utf8 $Log
$summary
