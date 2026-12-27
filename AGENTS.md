# 本库协作规范

本库独立于运行游戏的工程；只研究正式规则下 Celeste 1A 的最短原生章节时间。不要向上级仓库暂存文件。发布中间结果时区分原生可行纪录、保守下界、条件定理和未验证假设。

## 提交

用户已确认署名只留 Codex，提交入口由本库决定：

- 在本库根目录用原生 Git：先跑下述核验，`git add -- <明确路径>`，检查 `git diff --cached --check` 和暂存范围，再 `git commit -m "<中文，说明结论或改动>"`。不改写已有提交。
- 本库局部配置 Author 和 Committer 均为 `Codex <noreply@openai.com>`，不用共同作者署名，不将此设置改到全局。核对 `git var GIT_AUTHOR_IDENT`、`git var GIT_COMMITTER_IDENT`。首次提交或修复署名时用 `git show -s --format=fuller HEAD` 核对并向用户汇报实际哈希、作者、提交者和所有共同作者。
- 用户指定的远端是 `git@github.com:MechanicPig/Celeste-1A-Proof.git`。仅用 SSH，推送前核验本库、origin 与分支，不强推、不覆盖共享历史。

## 证据

- 默认核验：`python verify.py`、`python -m unittest discover -s tests -v`。改 Lean 时必须用 `lean -DwarningAsError=true` 检查对应文件；改物理时必须在约定环境实际重跑受影响的计算，并记录完整输入和差异。命令与依赖见 README。
- 采用只增不改的证据快照；修改结论写出替代证据和适用范围。旧错误要保留并说明为何不再采用。不能因为一次重跑通过就抹去偶发错误。
- 仅提交本人研究程序、数值证明和必要的非图像碰撞描述；不提交存档、游戏源代码、游戏素材、录像、现成 TAS 或个人环境路径。不得联网寻找或抄录现成输入。
- 候选剪枝单独保存，不得将其视为完备。凡删路径，要证明真实路径的必要条件并且有可复查的覆盖，不能以少数模拟轨迹替代。
