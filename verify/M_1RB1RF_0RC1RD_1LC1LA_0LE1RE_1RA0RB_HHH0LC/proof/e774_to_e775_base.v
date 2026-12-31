(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e12_to_e12_place d18_to_d26_hand e35_to_e702_origin e9_to_e16_pi r2_to_r6_sym r_to_t_count.
From L3 Require lin3e82_word.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e774_residue.
Local Open Scope Z_scope.
Definition scale (p:nat) := 4^Z.of_nat p.
Lemma scaleS p : scale (S p)=4*scale p.
Proof. unfold scale. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma scale_add p n : scale (p+n)=scale p*scale n.
Proof. unfold scale. rewrite Nat2Z.inj_add,Z.pow_add_r by lia. reflexivity. Qed.
Lemma scale_pos p : 0<scale p.
Proof. unfold scale. apply Z.pow_pos_nonneg;lia. Qed.
Lemma scale_div n p : (n<=p)%nat -> exists z,scale p=z*scale n.
Proof. intro H. exists (scale (p-n)). rewrite <-scale_add. f_equal. lia. Qed.
Definition marginSize P := 5*Z.of_nat (2*P+1)+16.
End lin3e774_residue.

Module lin3e775_drop.
Import lin3e82_word lin3t_round lin3b1_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e27_merge lin3e774_residue lin3e35_kap
 lin3e35_cst.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition aim w G := (Ew w-Z.of_N (G-2))%Z.
Lemma successor_kap q : (1<=q)%nat ->
 (kapG 1 (S q)=1+kapG 2 q)%N.
Proof.
 intro H. pose proof (LpN_ge5 q H).
 exact (kapG_split q 1 1 ltac:(lia)).
Qed.
Lemma low_correction q : (1<=q)%nat ->
 Cw (S q) false= -2*Z.of_nat q-Z.of_N (kapG 3 q)-10.
Proof.
 intro H. unfold Cw,Kc,offR. cbn [isOdd levF baseF tlen tc length regN N.eqb Pos.eqb].
 rewrite psiO_gen,(cQ_gen q H),successor_kap by lia. lia.
Qed.
Definition reserve q T := -T-2*Z.of_nat q-Z.of_N (kapG 3 q)-8.
Theorem child_shift q T g : (1<=q)%nat ->
 Z.of_N g=reserve q T -> (2<=g)%N ->
 aim (wFresh q) g=T+scale (S q).
Proof.
 intros H E B. destruct (fresh_word q H) as (_ & _ & _ & _ & _ & D).
 unfold reserve in E. change (kapG 3 q) with (cellsW (wFresh q)) in E. unfold aim,scale. lia.
Qed.
End lin3e775_drop.

Module lin3e775_base.
Import lin3e82_word lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e27_merge
 lin3e775_drop.
Local Open Scope N_scope. Local Open Scope Z_scope.
Definition lowAim q a G := Z.of_N (bOf (S q) a)+Cw (S q) false-Z.of_N (G-2).
Definition label (a b:N) := 6+3*Z.of_N a+Z.of_N b.
(* The head chooses a half of the register. The word and its price
   inside that half do not change. *)
Definition at_head q (hb:bool) (a:N) := if hb then (a+LpN (S q))%N else a.
Lemma low_word q w : okG w -> length w=S q ->
 let a:=(idx w+1)%N in
 (1<=a<=LpN (S q))%N /\
 (forall hb,enc (phiO (S q) (N.to_nat (at_head q hb a)))=reg hb w) /\
 Ew w=Z.of_N (bOf (S q) a)+Cw (S q) false.
Proof.
 intros K L a. destruct (okG_blk w K) as (_ & B & E). rewrite L in B,E.
 assert (D:(1<=a<=LpN (S q))%N) by (unfold a;lia).
 split;[exact D|]. split.
 - intro hb. pose proof (proj1 (reg_phi _ hb _ K L)) as R.
   rewrite (proj1 (phiFN_O _ _)) in R.
   replace (at_head q hb a) with (stOf (S q) hb (idx w));[exact R|].
   destruct hb;unfold stOf,lin3r20_jumpc.offR,a;cbn [at_head lin3r20_round.isOdd regN lin3r20_round.levF N.eqb Pos.eqb];lia.
 - pose proof (entry_price (S q) false w K L) as F. change (stOf (S q) false (idx w)) with a in F. lia.
Qed.
Lemma low_represent q a G : (1<=a<=LpN (S q))%N ->
 exists w, okG w /\ length w=S q /\ (idx w+1=a)%N /\
 (forall hb,enc (phiO (S q) (N.to_nat (at_head q hb a)))=reg hb w) /\ aim w G=lowAim q a G.
Proof.
 intro H. set (w:=blkN (S q) (a-1)).
 assert (K:okG w) by (apply blk_okG;lia).
 assert (L:length w=S q) by apply blkN_length.
 assert (E:idx w=(a-1)%N) by (apply idx_blkN;lia).
 destruct (low_word q w K L) as (_ & Reg & V).
 replace (idx w+1)%N with a in Reg,V by lia.
 exists w. split;[exact K|]. split;[exact L|].
 split;[lia|]. split;[exact Reg|]. unfold aim,lowAim. lia.
Qed.
Lemma descent_gap q a G :
 (1<=q)%nat -> (6<=G)%N ->
 Z.of_N G-Z.of_N (bOf (S q) a)=reserve q (lowAim q a G).
Proof.
 intros H B. unfold reserve,lowAim. rewrite low_correction by lia. lia.
Qed.
Definition pos q a b G n l rr :=
 cfgR l (N.to_nat b) (enc (phiO (S q) (N.to_nat a)))
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (dts n) rr).
Definition freshAt q n T v l rr :=
 cfgR (ls l [2%nat;Z.to_nat v]) 2 (reg true (wFresh q))
    (tc t1 *> [S0]^^(Z.to_nat (reserve q T)) *> trainR (dts n) rr).
Theorem low_descent q a b G n :
 (1<=q)%nat -> (a<=2*LpN (S q))%N -> (6<=G)%N ->
 0<=reserve q (lowAim q a G) ->
 forall l rr,pos q a b G n l rr -[tm]->* freshAt q n (lowAim q a G) (label a b) l rr.
Proof.
 intros H B D U l rr. pose proof (descent_gap q a G H D) as V.
 pose proof (lin3e12_place.level_run q t1 a G l (N.to_nat b)
   (trainR (dts n) rr) H (or_intror eq_refl) B ltac:(lia)) as R.
 rewrite (proj1 (fresh_word q ltac:(lia))) in R.
 unfold pos,freshAt,label.
 replace (Z.to_nat (6+3*Z.of_N a+Z.of_N b)) with (6+3*N.to_nat a+N.to_nat b)%nat by lia.
 replace (Z.to_nat (reserve q (lowAim q a G))) with (N.to_nat (G-bOf (S q) a)) by lia.
 exact R.
Qed.
End lin3e775_base.
