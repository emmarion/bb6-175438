(* How the register comes back from the last turn of the root, for every kind of level. *)
From L3 Require level_kind reading_step trail_broad level_death trail_front trail_words turn_half.
From L3 Require Import level_wake token_balance strip_visit.
From L3 Require trail_end.
From L3 Require row_after_cut.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require machine_rules.
Import machine_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require size_level register_state trail_end.
Import size_level level_death trail_broad register_state trail_end level_kind row_after_cut train_step.
Local Open Scope nat_scope.
(* How the last turn's register comes back.  c = true: a pinch, a fold or a line; its head digit is 1 and the meter follows it.
   c = false: a child; its head digit is 0, and the tape is the frozen child with a word behind it, which its register will read.
   Both take the same steps (reaches_step), so a run that ends in either is one statement (reaches). *)
Definition meets (c:bool) m (P:sst->Prop) (obj:side) (dst:Q*tape) : Prop :=
 if c then metS m P obj dst else
 exists X,reading_step.reads_to (level_wake.scE m) X obj P /\ dst=level_wake.leftC m X.
Definition reaches c m P obj src := exists dst,src -[tm]->+ dst /\ meets c m P obj dst.
Theorem reaches_step c m (P Q:sst->Prop) (obj obj2:side) src :
 (forall s,P s -> reading_step.reads_to s obj obj2 Q) ->
 reaches c m P obj src -> reaches c m Q obj2 src.
Proof.
 intros H (mid & Move & At). destruct c.
 - exact (met_step _ _ _ _ _ _ _ _ Move At H).
 - destruct At as (X & (o & l & s & Run & -> & Ps) & Tape). exists mid. split;[exact Move|].
   eexists. exact (conj (reading_step.reads_then _ _ _ _ _ _ _ Run (H s Ps)) Tape).
Qed.
Lemma reaches_after c m P obj src mid : src -[tm]->* mid -> reaches c m P obj mid -> reaches c m P obj src.
Proof. intros Run (dst & Move & At). exists dst. exact (conj (evstep_progress_trans _ _ _ _ Run Move) At). Qed.
(* The head digit of the register in front of the trail. *)
Local Notation head := strip_visit.head.
Lemma head_bit c : head c<=1. Proof. destruct c;cbn;lia. Qed.
Lemma seed_small o m : trail_end.tailSeedO o m<=4.
Proof. unfold trail_end.tailSeedO,trail_end.leftCountO. destruct (Nat.even m),(Nat.even _);repeat constructor. Qed.
Definition facing (b:bool) := if b then FE else F1.
(* A route: the front on which the register starts (rt_f: true is FE, false is F1), its width there (rt_w), and the run to it from the finished trail.
   o = the origin of the pairs: false on pinch, fold, child; true on the line. *)
Record Route (c o:bool) (m:nat) : Type := mkRoute {
 rt_f : bool; rt_w : nat;
 rt_band : PK (S m+2)+4<=rt_w<=3*PK (S m+2)+20;
 rt_open : let k:=S m+2 in forall X src,trail_end.tailAt o m (Lres m) X src ->
  reaches c m (stands (PK k) (head c) (facing rt_f) rt_w 2) X src }.
Arguments rt_f {c o m}. Arguments rt_w {c o m}. Arguments rt_band {c o m}. Arguments rt_open {c o m}.
Lemma rt_size {c o m} (RT:Route c o m) : 64<=rt_w RT<=3*PK (S m+2)+20.
Proof. destruct (large_scale (S m+2) ltac:(lia)) as (Big & _). pose proof (rt_band RT) as W. assert (PK (S m+2)=2*P0K (S m+2)+2) by reflexivity. lia. Qed.
(* A pass of a route: whatever the register does behind the trail, the route does. *)
Definition lands c o m X Q T := forall src,trail_end.tailAt o m (Lres m) X src -> reaches c m Q T src.
Lemma landed {c o m X Q T src mid} : src -[tm]->* mid -> trail_end.tailAt o m (Lres m) X mid -> lands c o m X Q T -> reaches c m Q T src.
Proof. intros Run At Land. exact (reaches_after _ _ _ _ _ _ Run (Land _ At)). Qed.
Theorem route_read {c o m} (RT:Route c o m) X (Q:sst->Prop) T : let k:=S m+2 in
 (forall d0,stands (PK k) (head c) (facing (rt_f RT)) (rt_w RT) 2 d0 ->
  reading_step.reads_to d0 X T Q) ->
 lands c o m X Q T.
Proof. intros k Go src At. exact (reaches_step _ _ _ _ _ _ _ Go (rt_open RT X src At)). Qed.
(* What the callers learn about the register behind the trail: it stands on one of the three fronts, and its width is w+1 or w+2. *)
Definition leavesAt c m w (s:sst) := exists fr v b,w<v<=w+2 /\ (fr=FV -> b=3) /\ stands (pair_place.upperP (S m+2)) (head c) fr v b s.
(* One turn costs PK+3 cells, so a visit that skips i turns can count from its own u or from u+i. *)
Definition exitW {c o m} (RT:Route c o m) u t := rt_w RT+u*(PK (S m+2)+3)+t-(trail_end.tailSeedO o m+2).
Lemma exit_width {c o m} (RT:Route c o m) u i t :
 exitW RT (u+i) t+trail_end.tailSeedO o m+2=rt_w RT+u*(PK (S m+2)+3)+i*(PK (S m+2)+3)+t.
Proof. unfold exitW. rewrite Nat.mul_add_distr_r. pose proof (rt_size RT). pose proof (seed_small o m). lia. Qed.
Theorem open_child m : let k:=S m+2 in Nat.even m=false -> leftCountO false m=1 -> forall X src,
 trail_end.tailAt false m (Lres m) X src -> reaches false m (stands (PK k) 0 F1 (PK k+4) 2) X src.
Proof.
 intros k Ev One X src At. pose proof (level_wake.EB_join m _ _ src Ev (trail_front.single_tail false m X src One At)) as Move. fold k in Move.
 destruct (level_kind.child_entry m Ev) as (d & Run & Front).
 assert (Seed:tailSeedO false m=1) by (unfold tailSeedO;rewrite Ev,One;reflexivity). rewrite Seed in Move.
 eexists. split;[exact Move|]. eexists. split;[do 3 eexists;exact (conj Run (conj eq_refl (stand (PK k) 128 (PK k) 0 F1 (PK k+4) 2 d ltac:(lia) ltac:(pose proof (proj1 (large_scale k ltac:(unfold k;lia)));unfold PK;lia) (le_n _) Front)))|].
 rewrite <-!markers. reflexivity.
Qed.
(* The routes: the pinch (2 mod 4), the fold (3 mod 4) and the line (1 mod 4), and the child (0 mod 4). *)
Local Ltac Zify.zify ::= machine_rules.zify_std. (* the terms below are transparent and stay as they are *)
Local Ltac fits m := destruct (large_scale (S m+2) ltac:(lia)) as (Big & _);assert (PKe:PK (S m+2)=2*P0K (S m+2)+2) by reflexivity;lia.
Definition route_odd m (Ev:Nat.even m=false) (Two:leftCountO false m=2) : Route true false m.
Proof. refine (mkRoute true false m true (2*PK (S m+2)+P0K (S m+2)+15) _ (fun X src=>trail_front.pinch_start m X src Ev Two)). abstract (fits m). Defined.
Definition route_even o m (Ev:Nat.even m=true) (One:trail_end.leftCountO o m=1) : Route true o m.
Proof. refine (mkRoute true o m false (PK (S m+2)+7) _ (trail_front.fold_start o m Ev One)). abstract (fits m). Defined.
Definition kid_at m (Ev:Nat.even m=false) (One:leftCountO false m=1) : Route false false m.
Proof. refine (mkRoute false false m false (PK (S m+2)+4) _ (open_child m Ev One)). abstract (fits m). Defined.
