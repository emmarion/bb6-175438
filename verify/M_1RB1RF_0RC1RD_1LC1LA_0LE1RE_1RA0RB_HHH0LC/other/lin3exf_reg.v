From L3 Require lin3ex7_all lin3ex7_c_ex1_branch lin3ex7_c_x54_level lin3ex7_c_x59_level lin3ex7_c_y03_level lin3ex7_c_y03_num lin3ex7_levels lin3ex7_pow lin3exd_reg lin3exd_stop lin3exf_root lin3y03_level lin3y03_num.
From Coq Require Import Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop.
Local Open Scope nat_scope.
Notation both := lin3y03_num.both.
Section W.
Context {wdt:lin3ex7_pow.Width}.
Lemma common_root n0 z r : lin3ex7_c_y03_level.commonT n0 z r=true -> lin3ex7_c_y03_num.rootT (level (S n0)) (lin3y03_level.gR r) (lin3y03_level.gC r)=true.
Proof. unfold lin3ex7_c_y03_level.commonT. cbv zeta. intro H. apply both in H;destruct H as (H & _). apply both in H. exact (proj2 H). Qed.
Ltac parts := repeat match goal with X:(match _ with true => _ | false => false end)=true |- _ => apply both in X;destruct X end.
Lemma reg_root n0 z r : lin3ex7_levels.regAnyW n0 z r=true -> lin3ex7_c_y03_num.rootT (level (S n0)) (lin3y03_level.gR r) (lin3y03_level.gC r)=true.
Proof.
 unfold lin3ex7_levels.regAnyW. intro H.
 destruct (lin3ex7_c_y03_level.regT n0 z r) eqn:E1; [|clear E1;destruct (lin3ex7_levels.foldThreeW n0 z r) eqn:E1;[|clear E1;destruct (lin3ex7_c_x54_level.regT1 n0 z r) eqn:E1;[|clear E1;destruct (lin3ex7_c_x59_level.regT2 n0 z r) eqn:E1;[|clear E1;rename H into E1]]]];
 unfold lin3ex7_c_y03_level.regT,lin3ex7_levels.foldThreeW,lin3ex7_c_x54_level.regT1,lin3ex7_c_x59_level.regT2,lin3ex7_c_ex1_branch.fullT in E1;cbv zeta in E1;parts;eapply common_root;eassumption.
Qed.
Lemma table_root k t : 9<=k -> (k mod 4=2 \/ k mod 4=3) -> lin3ex7_levels.tableW k t=true -> exists s Q,lin3ex7_c_y03_num.rootT k s Q=true.
Proof.
 intros K M T. unfold lin3ex7_levels.tableW in T.
 assert (H:exists r,lin3ex7_levels.regAnyW (k-5) (k-7) r=true).
 { destruct M as [M|M];rewrite M in T;destruct t as [r|r|r|r];try discriminate T;apply both in T;exists r;exact (proj2 T). }
 destruct H as (r & H). apply reg_root in H. replace (level (S (k-5))) with k in H by (unfold level;lia). eexists;eexists;exact H.
Qed.
End W.
Theorem levelOKw_root k : (k mod 4=2 \/ k mod 4=3) -> lin3ex7_levels.levelOKw k -> ~lin3exf_root.rootGapAt k.
Proof.
 intros M (w & t & T). assert (K:9<=k).
 { unfold lin3ex7_levels.tableW in T. destruct M as [M|M];rewrite M in T;destruct t;try discriminate T;apply both in T;apply Nat.leb_le;exact (proj1 T). }
 destruct (table_root (wdt:=w) k t K M T) as (s & Q & S). exact (lin3exf_root.root_gap_any w k s Q ltac:(lia) S).
Qed.
Theorem levelX_root k : (k mod 4=2 \/ k mod 4=3) -> lin3ex7_all.levelX k -> ~lin3exf_root.rootGapAt k.
Proof. intros M H. exact (levelOKw_root k M (lin3ex7_all.levelX_enough k H)). Qed.
Theorem levelX_both k : (k mod 4=2 \/ k mod 4=3) -> lin3ex7_all.levelX k -> ~lin3exd_stop.gapAt k /\ ~lin3exf_root.rootGapAt k.
Proof. intros M H. exact (conj (lin3exd_reg.levelX_stop k M H) (levelX_root k M H)). Qed.
