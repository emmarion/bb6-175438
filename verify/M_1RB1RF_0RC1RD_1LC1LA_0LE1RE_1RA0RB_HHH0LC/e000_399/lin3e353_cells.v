From L3 Require lin3c1_entry.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e51_wakef lin3e98_frz0 lin3e106_cons.
Import ListNotations.
From L3 Require Import lin3m2_ahalf lin3k_phi.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma overflow_cells p : 1<=p ->
 enc (dg (blk (S p) (Lp (S p) - 1)) ++ [0]) = T1 :: fzr p.
Proof.
 intro Hp. pose proof (fzr_eq p) as E. pose proof (lin3c1_entry.Lp_ge5 p Hp) as H5.
 unfold phiO in E.
 replace (2 * Lp p - 1 =? 0) with false in E by (symmetry; apply Nat.eqb_neq; lia).
 replace (2 * Lp p - 1 <=? Lp p) with false in E by (symmetry; apply Nat.leb_gt; lia).
 replace (2 * Lp p - 1 - Lp p - 1) with (Lp p - 2) in E by lia.
 cbn [enc dt repeat app] in E. injection E as E.
 cbn [Lp]. rewrite (lin3k_phi.blkS_A p (4 * Lp p + 1 - 1)) by lia.
 replace (4 * Lp p + 1 - 1 - 3 * Lp p - 2) with (Lp p - 2) by lia.
 cbn [dg pdig app enc dt repeat]. rewrite E. reflexivity.
Qed.
Lemma whole_cells p : 1<=p ->
 rl (enc (phiE (S p) 0))+cOv (S p)+Nfz p=8*Lp p+4*p+20.
Proof.
 intro H.
 pose proof (proj2 (cOv_spec (S p))) as O. apply roundT_cells in O.
 change (rl (enc (phiE (S p) 0))+0+cOv (S p)=
    6+rl (enc (dg (blk (S p) (Lp (S p)-1))++[0]))+0+3) in O.
 rewrite (overflow_cells _ H) in O. pose proof (rl_fz p). lia.
Qed.
