From L3 Require lin3e227_upper lin3e257_budget lin3e41_tow lin3e565_seed lin3e565_tail lin3e570_row lin3e570_slots lin3e572_depth lin3e572_real lin3e584_plan lin3e584_row lin3e634_seed lin3e653_find lin3e653_site lin3e653_start lin3e729_caller lin3e732_parent lin3e765_back lin3e766_base lin3e766_roll lin3e766_rows lin3e766_upper lin3e766_view lin3e767_back lin3e767_fund lin3e767_paid lin3e767_resume lin3e767_walk lin3e768_pass lin3e771_four lin3e771_resume lin3e771_rows lin3e771_third lin3f27_fold lin3f27_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e41_tow lin3e227_upper.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e653_find.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e653_start lin3e565_tail lin3e565_seed lin3e570_row lin3e570_slots.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e257_budget lin3e766_roll.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
From L3 Require Import lin3e570_row lin3e257_budget lin3e584_row lin3e584_plan lin3e653_site lin3e653_find lin3e729_caller lin3e732_parent lin3e766_roll lin3e766_view lin3e766_base lin3e766_upper lin3e766_rows lin3e767_back lin3e767_walk lin3e767_resume lin3e767_paid lin3e768_pass lin3e771_resume lin3e771_four lin3e771_third lin3e771_rows lin3e572_depth lin3e572_real lin3e570_slots lin3e565_seed lin3e565_tail lin3e653_start lin3e767_fund lin3e765_back lin3e634_seed lin3f27_link lin3f27_fold.
Import ListNotations.
Local Open Scope nat_scope.
Definition normalOK d r u m := m<=u \/ (tollL (dP d)<=rowPrice d r u)%Z.
Definition rowNormal (w:rowD) := let '(d,r,u,m,_):=w in normalOK d r u m.
Lemma returned_runs d r u m v T :
 normalOK d r u m -> returnedRuns d r u m v T=rowRuns d r u m v T.
Proof.
 intro H. unfold returnedRuns,rowRuns. cbv zeta.
 destruct (andb (u <? m) (rowPrice d r u <? tollL (dP d))%Z) eqn:E;[|reflexivity].
 apply andb_prop in E. destruct E as [A B]. apply Nat.ltb_lt in A. apply Z.ltb_lt in B.
 unfold normalOK in H. lia.
Qed.
Lemma rowsRuns_app a b T : rowsRuns (a++b) T=rowsRuns a (rowsRuns b T).
Proof.
 induction a as [|[[[[d r] u] m] v] a IH];[reflexivity|]. cbn [app rowsRuns]. rewrite IH. reflexivity.
Qed.
Definition rowOf d r u m : rowD := (d,r,u,m,returnFields d r u).
Definition parentOf d r h u m : rowD := (d,r,u,m,parentFields d r h ((u-h-4)/4) u).
Lemma retry_one d r u m T :
 normalOK d r u m -> retryRow d r u m T=rowsRuns [rowOf d r u m] T.
Proof. intro H. unfold retryRow. rewrite (returned_runs _ _ _ _ _ _ H). reflexivity. Qed.
Lemma parent_one d r h u m T :
 normalOK d r u m -> retryParent d r h u m T=rowsRuns [parentOf d r h u m] T.
Proof. intro H. unfold retryParent. rewrite (returned_runs _ _ _ _ _ _ H). reflexivity. Qed.
Definition thirdRow k :=
 rowOf (desc (thirdData k 0)) (base (thirdData k 0)) (horizonY k) (thirdLength (horizonX k)).
Definition fourthRow k :=
 rowOf (profile k 0) (amount k 0) (fourthAge k) (thirdLength (horizonY k)).
Definition extraFourth k :=
 rowOf (profile k 0) (amount k 0) (fourthAge k) (S (thirdLength (horizonY k))).
Lemma third_rows k T : rowNormal (thirdRow k) -> thirdRuns k T=rowsRuns [thirdRow k] T.
Proof. intro H. exact (retry_one _ _ _ _ T H). Qed.
Lemma fourth_rows k T : rowNormal (fourthRow k) -> fourthRuns k T=rowsRuns [fourthRow k] T.
Proof. intro H. exact (retry_one _ _ _ _ T H). Qed.
Lemma extra_fourth_rows k T : rowNormal (extraFourth k) -> extraRuns k T=rowsRuns [extraFourth k] T.
Proof. intro H. exact (retry_one _ _ _ _ T H). Qed.
Definition ordRow k i :=
 let d:=profile k (S i) in let r:=amount k (S i) in let m:=indexAge k i in
 rowOf d r (limitAt d r m) m.
Definition behindRows k z := List.map (ordRow k) (List.seq 0 z).
Lemma behind_rows k z T :
 List.Forall rowNormal (behindRows k z) -> behind k z T=rowsRuns (behindRows k z) T.
Proof.
 revert T. induction z as [|i IH]; intros T H;[reflexivity|].
 unfold behindRows in *. rewrite List.seq_S,List.map_app in H|-*. apply List.Forall_app in H. destruct H as [H1 H2].
 cbn [behind]. rewrite (IH _ H1),rowsRuns_app. f_equal.
 cbn [Nat.add List.map] in H2|-*. inversion H2 as [|? ? N _]; subst.
 exact (retry_one _ _ _ _ T N).
Qed.
Lemma above_rows k z T :
 rowNormal (fourthRow k) -> List.Forall rowNormal (behindRows k z) ->
 aboveRuns k z T=rowsRuns (fourthRow k::behindRows k z) T.
Proof.
 intros F H. rewrite above_four,(behind_rows _ _ _ H). exact (fourth_rows k _ F).
Qed.
Fixpoint nextRows k z b r m {struct b} : list rowD :=
 match b with
 | 0 => []
 | S a => let d:=profile k z in let h:=stride z in let u:=limitAt d r m in
          parentOf d r h u m::nextRows k (S z) a (next_input d r h) ((u-h-4)/4)
 end.
Definition shiftRows k z a : list rowD :=
 let d:=profile k (S z) in let r:=amount k (S z) in
 let m:=indexAge k z in let u:=limitAt d r m in
 match a with
 | 0 => []
 | S b => parentOf d r 3 u m::nextRows k (S (S z)) b (next_input d r 3) ((u-3-4)/4)
 end.
Lemma next_rows k b : forall z r m T,
 List.Forall rowNormal (nextRows k z b r m) -> nextRuns k z b r m T=rowsRuns (nextRows k z b r m) T.
Proof.
 induction b as [|a IH]; intros z r m T H;[reflexivity|].
 cbn [nextRuns nextRows] in H|-*. cbv zeta in H|-*. inversion H as [|? ? N H']; subst.
 rewrite (IH _ _ _ _ H'). exact (parent_one _ _ _ _ _ _ N).
Qed.
Lemma shift_rows k z a T :
 List.Forall rowNormal (shiftRows k z a) -> shiftRuns k z a T=rowsRuns (shiftRows k z a) T.
Proof.
 destruct a as [|b]; intro H;[reflexivity|].
 unfold shiftRuns,shiftRows in H|-*. cbv zeta in H|-*. inversion H as [|? ? N H']; subst.
 rewrite (next_rows _ _ _ _ _ _ H'). exact (parent_one _ _ _ _ _ _ N).
Qed.
Definition paidFields P x g : fields :=
 match spentSlot P x g with
 | (G::_,a,b) => (0,G,a,b)
 | ([],a,b) => (0,0%N,a,b)
 end.
Definition extraFields P x g : fields := (0,backGap P x g,@None N,@None N).
Lemma half_even u : u mod 2=0 -> S u/2=u/2.
Proof.
 intro E. pose proof (Nat.div_mod u 2 ltac:(lia)). pose proof (Nat.div_mod (S u) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)). lia.
Qed.
Lemma paid_row d r u m g T :
 u mod 2=0 ->
 afterPaid d r u m g T=rowRuns d r (S u) m (paidFields (dP d) (rowPrice d r u) g) T.
Proof. intro E. unfold afterPaid,rowRuns. cbv zeta. rewrite (half_even u E). reflexivity. Qed.
Lemma extra_row d r u m g T :
 u mod 2=0 ->
 afterExtra d r u m g T=rowRuns d r (S u) m (extraFields (dP d) (rowPrice d r u) g) T.
Proof. intro E. unfold afterExtra,rowRuns. cbv zeta. rewrite (half_even u E). reflexivity. Qed.
Definition paidRow k : rowD :=
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in let y:=horizonY k in
 (d,r,S y,thirdLength (horizonX k),paidFields (dP d) (rowPrice d r y) (slotFee d r y)).
Definition extraRow k : rowD :=
 let d:=desc (thirdData k 0) in let r:=base (thirdData k 0) in let y:=horizonY k in
 (d,r,S y,thirdLength (horizonX k),
  extraFields (dP d) (rowPrice d r y) (feeAt d r (thirdDate (thirdLength y)))).
Lemma paid_third_rows k T : horizonY k mod 2=0 -> paidThird k T=rowsRuns [paidRow k] T.
Proof. intro E. exact (paid_row _ _ _ _ _ T E). Qed.
Lemma extra_third_rows k T :
 horizonY k mod 2=0 -> rowNormal (extraFourth k) ->
 extraThird k T=rowsRuns [extraRow k;extraFourth k] T.
Proof.
 intros E N. unfold extraThird. cbv zeta. rewrite (extra_row _ _ _ _ _ _ E),(extra_fourth_rows k T N).
 reflexivity.
Qed.
