From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e626_kind lin3e615_edit lin3e552_start lin3e552_scan lin3e552_keep lin3e569_track lin3e570_row lin3e570_lift lin3e41_tow lin3e42_fast lin3e288_class lin3e227_room lin3e274_return lin3e213_train lin3e216_room lin3e20_zone lin3e558_quiet lin3e551_read lin3e34_tr.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma settle_ledger P l c r h w v :
 onLedger P l c r h w -> h mod 2=1 -> List.tl w=[] ->
 onLedger P l c r h (paidRows v w) /\ visible (paidRows v w)=(h/2,N.of_nat v,None,None).
Proof.
 intros [(rs & G & a & b & t & -> & S0 & L & U & T) E] H F.
 change (t=[]) in F. subst t. unfold exactCount in E. rewrite visible_row in E.
 pose proof (Nat.div_mod h 2 ltac:(lia)).
 destruct a;cbn [spare] in E;[lia|].
 rewrite paid_leaf. split.
 - split.
   + exists rs,(N.of_nat v),(@None N),(@None N),(@nil lev). split;[reflexivity|]. exact (conj S0 (conj L (conj U T))).
   + unfold exactCount. rewrite visible_row. exact E.
 - rewrite visible_row. replace (length rs) with (h/2) by lia. reflexivity.
Qed.
Lemma after_payment d r h z w v p :
 let P:=dP d in
 RegA P -> LvD d -> h mod 2=1 -> present d r (h-1) z ->
 observed P (rowIn d r (h-1)) z w -> List.tl w=[] ->
 payBand p (S (Pnx P)) v ->
 emptySlots d r h (N.of_nat v) (paidRows v w) [].
Proof.
 intros P R D H [[A B] C] O T [Y U].
 assert (N:z<>[]) by (destruct A as (rs & G & a & b & t & -> & _);discriminate).
 pose proof (conj (keep_record _ _ _ _ _ _ _ (proj1 (proj2 D)) A O)
   (keep_count _ _ _ _ _ N B O)) as M.
 replace (S (h-1)) with h in M by (clear - H;pose proof (Nat.div_mod h 2 ltac:(lia));lia).
 destruct (settle_ledger _ _ _ _ _ _ v M H T) as [L F].
 split.
 - split;[exact L|]. unfold stocked. rewrite F.
   change (B0of P (dM d)<=Z.of_N (N.of_nat v))%Z.
   apply large_B0;[exact R|exact (max_width d D)|].
   pose proof (lin3e274_return.next_scale P).
   pose proof (compare_p4 (S (Pnx P)) (p+S (Pnx P)) ltac:(lia)).
   pose proof (four_pos P). nia.
 - split;[exact F|]. destruct w as [|x [|y t]];try reflexivity;discriminate.
Qed.
