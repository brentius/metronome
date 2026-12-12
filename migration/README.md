# Migration branch

This branch is `metronome-v5.0` plus the files that normally live only on the development machine: `BOTS/`
(agent roles, plans, status, decisions), the Claude Code memory for this project, and a git bundle of the
never-pushed `trial/*` branches. Don't develop on this branch. Work on `metronome-v5.0` and pull these files out
as shown below, so they stay untracked there (`BOTS/` and `migration/` are git-ignored on the working branches).

## New machine

```powershell
git clone -c core.longpaths=true -b metronome-v5.0 https://github.com/brentius/metronome.git "jane street comp"
cd "jane street comp"
git archive -o m.tar origin/migration BOTS migration; tar -xf m.tar; Remove-Item m.tar
powershell -ExecutionPolicy Bypass -File migration\restore.ps1
```

Then follow `wiki/DEV_SETUP.md` for tools, and recreate credentials: `gh auth login`, the RunPod API key, and
`~/.jsc/jupyter_token`.
