# Run from the repo root after extracting BOTS/ and migration/ from origin/migration (see migration/README.md).
# Installs the Claude Code memory for this checkout's path and recreates the local-only branches and tag.
$ErrorActionPreference = "Stop"
$Repo = (git rev-parse --show-toplevel) -replace '/', '\'
$Here = Join-Path $Repo "migration"

# Claude Code keys project memory by the repo path with every non-alphanumeric character replaced by '-'.
$slug = $Repo -replace '[^A-Za-z0-9]', '-'
$mem = Join-Path $env:USERPROFILE ".claude\projects\$slug\memory"
New-Item -ItemType Directory -Force -Path $mem | Out-Null
Copy-Item (Join-Path $Here "claude-memory\*") $mem -Force
Write-Host "Claude memory -> $mem"

git fetch origin --tags --quiet
git fetch (Join-Path $Here "local-branches.bundle") "refs/heads/trial/*:refs/heads/trial/*" `
    "refs/tags/metronome-v4-blind-baseline-20261201:refs/tags/metronome-v4-blind-baseline-20261201"
foreach ($b in "metronome-v2.0", "metronome-v3.0") {
    git show-ref --verify --quiet "refs/heads/$b"
    if ($LASTEXITCODE -ne 0) { git branch $b e8f669fe9cdc6041becd9827b6f63d0f01c10873 }
}
git branch -vv
