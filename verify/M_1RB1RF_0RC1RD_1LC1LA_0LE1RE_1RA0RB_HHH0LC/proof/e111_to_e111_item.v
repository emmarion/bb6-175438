(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper.
From L3 Require Import b2_to_s3_walk e17_to_e54_endl e93_to_e191_boundary e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e194_cut.
Import lin3b1_jump lin3r13_psi lin3r19_jump lin3e190_merge lin3e191_boundary.
Local Open Scope nat_scope. Local Open Scope N_scope.
Fixpoint seek F (U:Z) (fuel:nat) (lo hi:N) :=
 match fuel with
 | O => hi
 | S k => let m := (lo+hi)/2 in
   if (U <=? psi F m)%Z then seek F U k lo m else seek F U k (m+1) hi
 end.
Definition stopAt F U := seek F U (N.to_nat (N.size (maxSN F))) 0 (maxSN F).
Definition remGap F U := Z.to_nat (psi F (stopAt F U)-U).
Definition deficit F (U:Z) := (U-psi F 0)%Z.
Lemma seek_spec F U fuel : forall lo hi, lo<=hi -> hi-lo < 2^N.of_nat fuel ->
 (lo=0 \/ (psi F (lo-1)<U)%Z) -> (U<=psi F hi)%Z ->
 let j := seek F U fuel lo hi in
 j<=hi /\ (U<=psi F j)%Z /\ (j=0 \/ (psi F (j-1)<U)%Z).
Proof.
 induction fuel as [|k IH];intros lo hi L W A B.
 - change (hi-lo<1) in W. replace lo with hi in * by lia. cbn [seek]. auto using N.le_refl.
 - rewrite Nat2N.inj_succ,N.pow_succ_r' in W.
   pose proof (N.div_mod (lo+hi) 2 ltac:(discriminate)).
   pose proof (N.mod_lt (lo+hi) 2 ltac:(discriminate)).
   cbn [seek]. destruct (Z.leb_spec U (psi F ((lo+hi)/2))) as [C|C].
   + destruct (IH lo ((lo+hi)/2) ltac:(clear - H L;lia) ltac:(clear - H L W;lia) A C) as [J R].
     split;[(clear - H J L;lia)|exact R].
   + assert (lo<hi) by (destruct (N.eq_dec lo hi);[replace ((lo+hi)/2) with hi in C by (clear - H e;lia)|];lia).
     apply IH;try lia. right. replace ((lo+hi)/2+1-1) with ((lo+hi)/2) by (clear - H H1;lia). exact C.
Qed.
Lemma stop_spec F U : (U<=psi F (maxSN F))%Z ->
 cutoff F (stopAt F U) (remGap F U) U.
Proof.
 intro H. assert (W:maxSN F - 0 < 2^N.of_nat (N.to_nat (N.size (maxSN F)))).
 { rewrite N.sub_0_r,N2Nat.id. apply N.size_gt. }
 destruct (seek_spec F U _ _ _ (N.le_0_l _) W (or_introl eq_refl) H) as (B & E & A).
 fold (stopAt F U) in B,E,A. split;[exact B|]. split;[unfold offset,remGap;lia|exact A].
Qed.
Lemma increasing F i j : famOK F -> j<=maxSN F -> i<=j -> (psi F i<=psi F j)%Z.
Proof.
 intros K J I. pose proof (psi_mono F j (j-i) K J ltac:(lia)) as A.
 replace (j-(j-i)) with i in A by lia. exact A.
Qed.
Lemma cutoff_le F U j h i : famOK F -> cutoff F j h U -> (U<=psi F i)%Z -> j<=i.
Proof.
 intros K (B & E & A) I. destruct (N.le_gt_cases j i);auto.
 destruct A;[lia|]. pose proof (increasing F i (j-1) K ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem exact_stop F U : famOK F -> (U<=psi F (maxSN F))%Z ->
 let j:=stopAt F U in let h:=remGap F U in
 cutoff F j h U /\
 (Z.of_N (usedFN F j j) - Z.of_nat h = deficit F U)%Z /\
 (j=0 \/ (1<=j /\ N.of_nat h < usedFN F j 1)).
Proof.
 intros K B j h. pose proof (stop_spec _ _ B) as C. split;[exact C|].
 fold j h in C. destruct C as (L & E & A). unfold offset in E.
 pose proof (used_psi F j j K L (N.le_refl _)) as D. rewrite N.sub_diag in D.
 split;[unfold deficit;lia|]. destruct (N.eq_dec j 0);[auto|].
 pose proof (used_psi F j 1 K L ltac:(lia)). lia.
Qed.
End lin3e194_cut.

Module lin3e111_item.
Import lin3c3_marker lin3e51_sweepv.
Inductive item := XO (o : sobj) | XM (h : N).
Fixpoint itemsV (its : list item) (rr : side) : side :=
  match its with
  | [] => rr
  | XO o :: t => objsV [o] (itemsV t rr)
  | XM h :: t => mk6 *> [S0]^^(N.to_nat h) *> itemsV t rr
  end.
End lin3e111_item.
