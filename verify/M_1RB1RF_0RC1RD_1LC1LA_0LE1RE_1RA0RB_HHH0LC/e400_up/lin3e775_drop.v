From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3r20_round lin3r20_jumpc lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e774_switch lin3e35_hcr lin3e9_inv.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e35_kap lin3e35_cst.
Local Open Scope Z_scope.
Definition childWord q := blkN q (LpN q-3).
Lemma successor_kap q : (1<=q)%nat ->
 (kapG 1 (S q)=1+kapG 2 q)%N.
Proof.
 intro H. pose proof (LpN_ge5 q H).
 exact (kapG_split q 1 1 ltac:(lia) ltac:(lia)).
Qed.
Lemma low_correction q : (1<=q)%nat ->
 Cw (S q) false= -2*Z.of_nat q-Z.of_N (kapG 3 q)-10.
Proof.
 intro H. unfold Cw,Kc,offR. cbn [isOdd levF baseF tlen tc length regN N.eqb Pos.eqb].
 rewrite psiO_gen,uE_zero,(cQ_gen q H),successor_kap by lia. lia.
Qed.
Lemma child_top q : (1<=q)%nat ->
 let w:=childWord q in
 okG w /\ length w=q /\ idx w=(LpN q-3)%N /\ (1<=idx w)%N /\
 Ev w=scale (S q)+Cw (S q) false.
Proof.
 intros H w. pose proof (LpN_ge5 q H) as B.
 assert (K:okG w) by (apply blk_okG;lia).
 assert (L:length w=q) by apply blkN_length.
 assert (I:idx w=(LpN q-3)%N) by (apply idx_blkN;lia).
 split;[exact K|]. split;[exact L|]. split;[exact I|]. split;[lia|].
 pose proof (idx3 w (okG_fex w K)) as D. rewrite L,I in D.
 rewrite low_correction by lia. unfold scale. pose proof (pow4_L q).
 change (cellsW w) with (kapG 3 q) in D. lia.
Qed.
Lemma child_entry q : (1<=q)%nat ->
 enc (phiO q (2*Lp q-2))=reg true (childWord q).
Proof.
 intro H. destruct (child_top q H) as (K & L & I & J & _).
 pose proof (proj1 (reg_phi q true _ K L J)) as E.
 rewrite (proj1 (phiFN_O _ _)),I in E. unfold stOf,offR in E.
 cbn [isOdd levF regN N.eqb Pos.eqb] in E.
 pose proof (LpN_ge5 q H). rewrite LpN_eq in *.
 replace (N.to_nat (N.of_nat (Lp q)-3+(N.of_nat (Lp q)+1))) with (2*Lp q-2)%nat in E by lia.
 exact E.
Qed.
Definition reserve q T := -T-2*Z.of_nat q-Z.of_N (kapG 3 q)-8.
Theorem child_shift q T g : (1<=q)%nat ->
 Z.of_N g=reserve q T -> (2<=g)%N ->
 aim (childWord q) g=T+scale (S q).
Proof.
 intros H E B. destruct (child_top q H) as (_ & _ & _ & _ & D).
 rewrite low_correction in D by lia. unfold reserve in E. unfold aim. lia.
Qed.
