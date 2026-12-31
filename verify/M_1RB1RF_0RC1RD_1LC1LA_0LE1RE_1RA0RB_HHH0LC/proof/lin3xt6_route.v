From L3 Require Import b2_to_s3_walk e112_to_e216_room e122_to_i44_rear e131_to_f79_base e134_to_i06_rear e221_to_e308_gate e331_to_e709_stage
 e450_to_xw2_fold e708_to_v21_tight e74_to_e96_ind f01_to_xw2_walk f80_to_xv9_deep e22_to_e57_ev d0_to_e18_cycle.
From L3 Require lin3h94_tail.
From L3 Require Import e556_to_i44_tape.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3r_rules.
Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e108_l1s lin3e35_kap lin3e93_sweep lin3e705_end.
Import lin3e108_l1s lin3e35_kap lin3e96_ind lin3e331_unit lin3e93_sweep lin3e707_token lin3e705_end lin3i03_meter lin3xt6_core.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* How the last turn's register comes back.  c = true: a pinch, a fold or a line; its head digit is 1 and the meter follows it.
   c = false: a child; its head digit is 0, and the tape is the frozen child with a finite word behind it, which its register will read.
   Both take the same steps (reaches_step), so a run that ends in either is one statement (reaches). *)
Definition meets (c:bool) m (P:sst->Prop) (obj:side->side) (dst:Q*tape) : Prop :=
 if c then metS m P obj dst else
 exists X,lin3f79_base.reads_to (lin3e112_join.scE m) X (obj 0inf) P /\ lin3e25_body.Fin X /\ dst=lin3e112_join.leftC m X.
Definition reaches c m P obj src := exists dst,src -[tm]->+ dst /\ meets c m P obj dst.
Theorem reaches_step c m (P Q:sst->Prop) (obj obj2:side->side) src :
 (forall s,P s -> lin3f79_base.reads_to s (obj 0inf) (obj2 0inf) Q) ->
 reaches c m P obj src -> reaches c m Q obj2 src.
Proof.
 intros H (mid & Move & At). destruct c.
 - destruct (met_step _ _ _ _ _ _ _ H At) as (dst & Next & Hit). exists dst. exact (conj (progress_evstep_trans _ _ _ _ Move Next) Hit).
 - destruct At as (X & (o & l & s & Run & -> & Ps) & Tape). exists mid. split;[exact Move|].
   eexists. exact (conj (lin3f79_base.reads_then _ _ _ _ _ _ _ Run (H s Ps)) Tape).
Qed.
Lemma reaches_weaken c m (P Q:sst->Prop) obj src : (forall s,P s -> Q s) -> reaches c m P obj src -> reaches c m Q obj src.
Proof. intro H. apply reaches_step. intros s At. exists (fun r:side=>r),0,s. exact (conj (lin3f79_base.StepOKL_id s) (conj eq_refl (H s At))). Qed.
Lemma reaches_after c m P obj src mid : src -[tm]->* mid -> reaches c m P obj mid -> reaches c m P obj src.
Proof. intros Run (dst & Move & At). exists dst. exact (conj (evstep_progress_trans _ _ _ _ Run Move) At). Qed.
(* The head digit of the register in front of the trail. Its margin is lin3xs6_rel.entry on every route. *)
Local Notation head := lin3f80_f55_rows.head.
Local Notation entry := lin3xs6_rel.entry.
Lemma head_bit c : head c<=1. Proof. destruct c;cbn;lia. Qed.
Lemma entry_fit : (1<=entry<=536870911)%Z. Proof. split;discriminate. Qed.
Lemma entry_size m : (1<=entry+1<=Z.of_nat (lin3e223_place.upperP (S m+2)))%Z.
Proof. pose proof (proj1 (large_scale (S m+2) ltac:(lia))). unfold entry,lin3e223_place.upperP,lin3e20_zone.Pnx,PK. lia. Qed.
Lemma seed_small o m : lin3e705_end.tailSeedO o m<=4.
Proof. unfold lin3e705_end.tailSeedO,lin3e705_end.leftCountO. destruct (Nat.even m),(Nat.even _);repeat constructor. Qed.
(* A route: the front on which the register starts (rt_f: true is FE, false is F1), its width there (rt_w), and the run to it from the finished trail.
   o = the origin of the pairs: false on pinch, fold, child; true on the line. *)
Record Route (c o:bool) (m:nat) : Type := mkRoute {
 rt_f : bool; rt_w : nat;
 rt_band : PK (S m+2)+4<=rt_w<=3*PK (S m+2)+20;
 rt_open : let k:=S m+2 in forall os R src,lin3h94_tail.tailAt o m (Lres m) os R src ->
  reaches c m (frontAt (head c) entry (p4 (PK k)) (facing rt_f) rt_w 2) (den (runsL k os R)) src }.
Arguments rt_f {c o m}. Arguments rt_w {c o m}. Arguments rt_band {c o m}. Arguments rt_open {c o m}.
Lemma rt_size {c o m} (RT:Route c o m) : 64<=rt_w RT<=3*PK (S m+2)+20.
Proof. destruct (large_scale (S m+2) ltac:(lia)) as (Big & _). pose proof (rt_band RT) as W. assert (PK (S m+2)=2*P0K (S m+2)+2) by reflexivity. lia. Qed.
(* A pass of a route: whatever the register does behind the trail, the route does. *)
Definition lands c o m os R Q T := forall src,lin3h94_tail.tailAt o m (Lres m) os R src -> reaches c m Q (den T) src.
Lemma landed {c o m os R Q T src mid} : src -[tm]->* mid -> lin3h94_tail.tailAt o m (Lres m) os R mid -> lands c o m os R Q T -> reaches c m Q (den T) src.
Proof. intros Run At Land. exact (reaches_after _ _ _ _ _ _ Run (Land _ At)). Qed.
Theorem route_read {c o m} (RT:Route c o m) os R (Q:sst->Prop) T : let k:=S m+2 in
 (forall d0,frontAt (head c) entry (p4 (PK k)) (facing (rt_f RT)) (rt_w RT) 2 d0 ->
  lin3f79_base.reads_to d0 (den (runsL k os R) 0inf) (den T 0inf) Q) ->
 lands c o m os R Q T.
Proof. intros k Go src At. exact (reaches_step _ _ _ _ _ _ _ Go (rt_open RT os R src At)). Qed.
(* What the callers learn about the register behind the trail: it stands on one of the three fronts, and its width is w+1 or w+2. *)
Definition leavesAt c m w (s:sst) := exists fr v,w<v<=w+2 /\ standsOn (head c) (entry+1) (p4 (lin3e223_place.upperP (S m+2))) fr v s.
(* One turn costs PK+3 cells, so a visit that skips i turns can count from its own u or from u+i. *)
Definition exitW {c o m} (RT:Route c o m) u t := rt_w RT+u*(PK (S m+2)+3)+t-(lin3e705_end.tailSeedO o m+2).
Lemma exit_width {c o m} (RT:Route c o m) u i t :
 exitW RT (u+i) t+lin3e705_end.tailSeedO o m+2=rt_w RT+u*(PK (S m+2)+3)+i*(PK (S m+2)+3)+t.
Proof. unfold exitW. rewrite Nat.mul_add_distr_r. pose proof (rt_size RT). pose proof (seed_small o m). lia. Qed.
Theorem open_child m : let k:=S m+2 in Nat.even m=false -> leftCountO false m=1 -> forall os R src,
 lin3h94_tail.tailAt false m (Lres m) os R src -> reaches false m (frontAt 0 entry (p4 (PK k)) F1 (PK k+4) 2) (den (runsL k os R)) src.
Proof.
 intros k Ev One os R src At. pose proof (lin3e112_join.EB_join m _ _ _ src Ev (lin3i03_fold.single_tail false m os R src One At)) as Move. fold k in Move.
 destruct (lin3f10_entry.child_entry m Ev) as (d & Run & Front).
 assert (Seed:tailSeedO false m=1) by (unfold tailSeedO;rewrite Ev,One;reflexivity). rewrite Seed in Move.
 eexists. split;[exact Move|]. eexists. split;[do 3 eexists;exact (conj Run (conj eq_refl Front))|].
 rewrite <-!markers. split;[apply lin3e112_join.Fin_trailR,lin3e25_body.Fin_den|reflexivity].
Qed.
(* The routes: the pinch (2 mod 4), the fold (3 mod 4) and the line (1 mod 4), and the child (0 mod 4). *)
Local Ltac Zify.zify ::= lin3r_rules.zify_std. (* the terms below are transparent and stay as they are *)
Local Ltac fits m := destruct (large_scale (S m+2) ltac:(lia)) as (Big & _);assert (PKe:PK (S m+2)=2*P0K (S m+2)+2) by reflexivity;lia.
Definition route_odd m (Ev:Nat.even m=false) (Two:leftCountO false m=2) : Route true false m.
Proof. refine (mkRoute true false m true (2*PK (S m+2)+P0K (S m+2)+15) _ (fun os R src=>lin3zg_pinch.pinch_start m os R src Ev Two)). abstract (fits m). Defined.
Definition route_even o m (Ev:Nat.even m=true) (One:lin3e705_end.leftCountO o m=1) : Route true o m.
Proof. refine (mkRoute true o m false (PK (S m+2)+7) _ (lin3x07_ffold.fold_start o m Ev One)). abstract (fits m). Defined.
Definition kid_at m (Ev:Nat.even m=false) (One:leftCountO false m=1) : Route false false m.
Proof. refine (mkRoute false false m false (PK (S m+2)+4) _ (open_child m Ev One)). abstract (fits m). Defined.
