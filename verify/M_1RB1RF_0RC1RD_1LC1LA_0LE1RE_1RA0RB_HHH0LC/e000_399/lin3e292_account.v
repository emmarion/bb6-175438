From BusyCoq Require BB62 Helper.
From L3 Require Import lin3e16_turn lin3e136_gap lin3e213_train lin3e233_word lin3e233_middle.
From Coq Require List. Import Coq.Lists.List.ListNotations.
From L3 Require Import lin3e38_lvk.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e82_word lin3e17_any lin3e15_psi lin3e107_cfold lin3r19_jump lin3e9_unit lin3r20_jumpc lin3e190_merge lin3e194_cut lin3e232_odd lin3e196_contact lin3e122_dig lin3e65_child lin3e191_boundary lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma odd_cells q j h s G : (5<=q)%nat ->
 oddHit q j h (shortOdd q s G) -> lin3e233_middle.middle q (atOdd q s G) ->
 exists W, Rep (firstOdd q (atOdd q s G)) W (N.of_nat h) /\
 (clS (firstOdd q (atOdd q s G)) W=cellsFN (FO q t1) j) /\
 forall l m r, scene (FO q t1) j l m h r =
 cfgS (firstOdd q (atOdd q s G)) W l m ([S0]^^h *> r).
Proof.
 intros Q (_ & (_ & J) & _ & _ & D) (L & _).
 pose proof (used_psi (FO q t1) j j (or_intror eq_refl) J (N.le_refl _)) as E.
 rewrite N.sub_diag,!psi_t1 in E. unfold shortOdd in D.
 assert (P:psi (FO q tE) j-Z.of_nat h=psi (FO q tE) s-Z.of_N G) by lia.
 pose proof (lin3e38_lvk.p4_lin q Q) as V. rewrite <-p4_eq in V.
 unfold atOdd in L. rewrite fourS in L.
 assert (H:(N.to_nat j<=2*Lp q)%nat).
 { change (j<=2*LpN q)%N in J. rewrite LpN_eq in J. lia. }
 destruct (upper_region q _ H ltac:(rewrite UO_psi by exact H;rewrite N2Nat.id,<-p4_eq,fourS;lia))
   as (W & R & T & X & A).
 apply (f_equal N.of_nat) in A. rewrite !N2Nat.id in A.
 destruct (identify [0%nat] q t1 W eq_refl R T X (or_intror eq_refl)) as (_ & _ & C & M).
 change (phiFN (FO q t1) (stOf q true (idx W))=((2%nat::[0%nat])++dg W++[0%nat],t1)) in C.
 rewrite A in C.
 change (psi (FO q t1) (stOf q true (idx W))=Ew W+lin3e190_merge.bias [0%nat] q t1) in M.
 rewrite A,psi_t1 in M. unfold lin3e190_merge.bias in M.
 change (psi (FO q tE) j-1=Ew W+lin3r20_jumpc.Kc (FO q t1) (regN true)) in M.
 rewrite Kc_hb,<-p4_eq in M.
 exists W. split.
 - split;[intro Z0;rewrite Z0 in T;cbn in T;lia|]. split;[exact T|]. split;[reflexivity|].
   unfold Eh,atOdd. change (hv [0%nat]) with 0. lia.
 - split;[unfold cellsFN;rewrite C;reflexivity|].
   intros l m r. unfold scene. rewrite C. unfold cfgS,firstOdd. rewrite cfgK_P by discriminate. reflexivity.
Qed.
Local Open Scope nat_scope.
Lemma no_truncation q s G m :
 let F:=FO q t1 in let U:=offset F s (N.to_nat G) in
 let j:=stopAt F U in let h:=remGap F U in
 (s<=2*LpN q)%N ->
 cellsFN F j+h<=mass F s (N.to_nat m) (N.to_nat G).
Proof.
 intros F U j h T.
 assert (K:famOK F) by (right;reflexivity).
 assert (B:(s<=maxSN F)%N) by exact T.
 assert (A:(U<=psi F s)%Z) by (unfold U,offset;lia).
 pose proof (proj1 (exact_stop F U K
    (Z.le_trans _ _ _ A (increasing F s _ K (N.le_refl _) B)))) as C.
 change (cutoff F j h U) in C.
 pose proof (cutoff_le _ _ _ _ _ K C A) as D.
 pose proof (proj1 (proj2 C)) as E.
 unfold U,offset,psi in E. unfold mass. lia.
Qed.
