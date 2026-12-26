From BusyCoq Require TM.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3s7_blk lin3r20_jumpc lin3e35_wok.
Import ListNotations.
From L3 Require Import lin3e485_digits.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Fixpoint loss (w:list ps) : N := match w with
| [] => 0 | lin3k_phi.pA::v => 1+loss v | _::v => loss v end.
Lemma lead_bound d : loss (lead d)<=3.
Proof.
 do 7 (destruct d as [|d];[vm_compute;congruence|]).
 change (loss (core d)<=3). induction d as [|d IH];[vm_compute;congruence|].
 exact IH.
Qed.
Lemma lead_good d : List.hd pC (lead d)<>lin3k_phi.pA.
Proof. do 7 (destruct d as [|d];[discriminate|]). discriminate. Qed.
Lemma keep_slack w : NF w -> forall t l s, okS t=Some(l,s) -> loss w<=s ->
 exists l' s', okS (w++t)=Some(l',s') /\ s<=s'+loss w.
Proof.
 induction w as [|x w IH]; intros H t l s E B.
 - exists l,s. split;[exact E|lia].
 - inversion H as [|? ? F G];subst.
   assert (D:loss w<=s).
   { destruct x;cbn [loss] in B;lia. }
   destruct (IH G _ _ _ E D) as (v & r & L & U).
   assert (P:1<=v) by (rewrite (okS_len _ _ _ L);apply LpN_pos).
   cbn [app]. destruct x;try discriminate;
    change (okS (w++t)=Some(v,r)) in L;cbn [loss] in *;
    cbn [okS];rewrite L.
   all: try (eexists _,_;split;[reflexivity|lia]).
   rewrite (proj2 (N.leb_le 1 r) ltac:(lia)). eexists _,_;split;[reflexivity|lia].
Qed.
Lemma prefix_slack d t l s : okS t=Some(l,s) -> 3<=s ->
 exists l' s', okS (lead d++t)=Some(l',s') /\ LpN (length (lead d++t)-1)<=s'+1.
Proof.
 intros T B. pose proof (lead_nf d) as F. pose proof (lead_bound d) as V.
 pose proof (lead_good d) as G. pose proof (lead_length d) as L.
 destruct (lead d) as [|x w];[cbn in L;lia|].
 inversion F as [|? ? H U];subst.
 assert (M:loss w<=s) by (destruct x;cbn [loss] in V;lia).
 destruct (keep_slack _ U t l s T M) as (v & a & R & _).
 pose proof (okS_len _ _ _ R) as Y.
 cbn [app length]. replace (S (length (w++t))-1)%nat with (length (w++t)) by lia.
 destruct x;try discriminate;try (exfalso;apply G;reflexivity).
 all: cbn [okS];rewrite R;eexists _,_;split;[reflexivity|lia].
Qed.
