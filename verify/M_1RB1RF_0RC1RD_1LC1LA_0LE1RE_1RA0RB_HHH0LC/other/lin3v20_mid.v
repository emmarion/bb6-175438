From L3 Require lin3e20_zone lin3e41_tow lin3e565_seed lin3e584_row lin3e626_kind lin3f27_fold lin3h53_stack lin3h62_rows lin3h69_blankG lin3i25_sizes lin3i31_tower lin3i34_ten lin3i37_bridge lin3i38_kept lin3i38_root lin3i41_bridge lin3i42_end lin3v17_line.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e41_tow lin3e20_zone.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowsT := lin3h53_stack.rowsT.
Local Notation tcnt := lin3i37_bridge.tcnt.
Local Notation tieOK := lin3i37_bridge.tieOK.
Local Notation dscG := lin3i31_tower.dscG.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation risenOver := lin3i41_bridge.risenOver.
Local Notation rowP := lin3i25_sizes.rowP.
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Local Notation profile := lin3e584_row.profile.
Local Notation tieRows := lin3i42_end.tieRows.
Local Notation presentAll := lin3i42_end.presentAll.
Local Notation liftP := lin3f27_fold.liftP.
Fixpoint tieL (l:rowsT) (qs:list nat) : list (ldat*Z*nat) :=
 match l with
 | [] => []
 | (d,r,h)::l' => (d,r,thirdDate (h+tcnt l' (List.tl qs))+List.hd 0 qs)::tieL l' (List.tl qs)
 end.
Fixpoint tieC (l:rowsT) (qs:list nat) : list lin3f27_fold.rowD :=
 match l with
 | [] => []
 | (d,r,h)::l' => let u:=thirdDate (h+tcnt l' (List.tl qs))+List.hd 0 qs in
    (d,r,u,u,cutFields d r (h+tcnt l' (List.tl qs)) (List.hd 0 qs))::tieC l' (List.tl qs)
 end.
Lemma tie_len l : forall qs, length (tieL l qs)=length l.
Proof. induction l as [|[[d r] h] l IH];intro qs;[reflexivity|]. cbn [tieL length]. rewrite IH. reflexivity. Qed.
Lemma skip_tl (A:Type) n (t:list A) : skipn (S n) t=skipn n (List.tl t).
Proof. destruct t as [|a t];[destruct n;reflexivity|reflexivity]. Qed.
Lemma tie_present l : forall qs P g u t w, tieOK l qs P g u -> risenOver l qs t w ->
 presentAll P (tieL l qs) t /\ skipn (length l) t=w /\ tieRows (tieL l qs) t=tieC l qs.
Proof.
 induction l as [|[[d r] h] l IH];intros qs P g u t w OK Rs.
 - cbn [risenOver] in Rs. subst w. repeat split.
 - cbn [tieOK] in OK. destruct OK as (EP & _ & _ & _ & _ & _ & _ & OK').
   cbn [risenOver] in Rs. destruct Rs as (Pz & Vz & Rs').
   destruct (IH _ _ _ _ _ _ OK' Rs') as (A & B & C).
   cbn [tieL tieC presentAll tieRows length]. rewrite skip_tl.
   split;[split;[symmetry;exact EP|split;[exact Pz|rewrite EP;exact A]]|].
   split;[exact B|]. rewrite Vz,C. reflexivity.
Qed.
Lemma lift_row C n : forall i, liftP n (rowP C i)=rowP C (n+i).
Proof.
 induction n as [|n IH];intro i;[reflexivity|].
 cbn [lin3f27_fold.liftP]. change (Pnx (rowP C i)) with (rowP C (S i)). rewrite IH. f_equal. lia.
Qed.
Lemma lift_row0 C n : liftP n C=rowP C n.
Proof. rewrite <-(Nat.add_0_r n) at 2. exact (lift_row C n 0). Qed.
Lemma top_scale ka : 7<=ka -> dP (dscG ka (S (ka-6)))=dP (profile ka (S (ka-7))).
Proof.
 intro K. rewrite lin3i34_ten.dsc_size,<-(lin3v17_line.lift_top ka (ka-7) (3+(ka-7)) ltac:(lia) eq_refl),lift_row0.
 f_equal. lia.
Qed.
Lemma far_window kd sk pk tt e1 C2 rho : lin3h62_rows.kindCase kd sk pk tt e1 ->
 let s:=lin3e626_kind.nextKind sk rho in let p:=lin3e626_kind.nextSize sk pk (S C2) rho in
 (forall one, s<>lin3e626_kind.Swept one) /\ C2+e1<=p<=C2+e1+2.
Proof.
 intros KC s p. pose proof (lin3h69_blankG.next_case kd sk pk tt e1 (S C2) rho KC) as NC. fold s p in NC.
 clearbody s p. split.
 - intros one E. subst s.
   destruct NC as [(_ & E0 & _)|[(_ & _ & E0 & _)|[(_ & _ & E0 & _)|[(_ & _ & E0 & _)|(_ & _ & E0 & _)]]]];discriminate E0.
 - destruct NC as [(_ & _ & E)|[(_ & _ & _ & E)|[(_ & _ & _ & E)|[(_ & _ & _ & E)|(_ & _ & _ & E)]]]];lia.
Qed.
Definition midRows (lt:rowsT) (qs:list nat) (ws wz:list lin3f27_fold.rowD) : Prop :=
 wz=lin3i38_root.bump ws++tieC lt qs /\ exists t w,risenOver lt qs t w.
