(* One visit of a row: a register crosses the gaps of a train, each contact leaves a pair, and the merge ends it. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List NArith ZArith Lia.
From L3 Require fall_free tape_runs row_gaps train_left contact_word word_value register_head fall_early.

Import machine_rules sweep_tape sweep_round register_round row_gaps register_jump tape_walk register_cost train_left
 fall_free price_register word_block word_value(Ew, edg) word_cell_count contact_word register_head register_state register_cells raw_register.
Local Open Scope nat_scope.
(* The head has walked back to the left end L; the side v lies behind the
   two zeros at the head. What the walk went over is in v only. *)
Notation ready L v := (sweep_round.CHr L [] [Tp] v).
Lemma ready_zeros l K m v : sweep_round.CHr l K (repeat Tp (S m)) v = sweep_round.CHr l K [Tp] ([S0]^^m *> v).
Proof. unfold sweep_round.CHr. cbn [repeat]. rewrite <- (app_nil_r (repeat Tp m)). change (Tp :: ?u) with ([Tp] ++ u). cbn [app rs]. rewrite rs_repP. reflexivity. Qed.
(* A walk over a label turns it into a gap and a marker. *)
Lemma label_back l X v : (2 <= X)%N -> ready (ls l (btoks [X])) v -[tm]->* ready l ([S0]^^(N.to_nat (X - 2)) *> [S1]^^6 *> v).
Proof. intro H. rewrite N2Nat.inj_sub. exact (register_view.walk_return (N.to_nat X) l v ltac:(lia)). Qed.
(* The price of a register of size P+1 that brings the amount r, and just as well the amount that a register of the price r brings. *)
Definition priceOf P r := (AP P - 6 * Z.of_N (LpN P) - r)%Z.
Lemma priceOf_sub P r : priceOf P r = (priceOf P 0 - r)%Z.
Proof. unfold priceOf. lia. Qed.
Lemma priceOf_twice P r : priceOf P (priceOf P r) = r.
Proof. unfold priceOf. lia. Qed.
(* A register of size P+1 that brings the amount r and the label X to the tape R. The amount is what the gap leaves when the register has lost a size. *)
Definition brings P (r : Z) (X : N) l R c := exists C, stands P (priceOf P r) (Z.of_N X) C /\ c = C l R.
Lemma brings_two {P r X l R c} : brings P r X l R c -> (2 <= X)%N.
Proof. intros (C & W & _). pose proof (stands_two W). lia. Qed.
Lemma stands_brings {P y X C} l R : stands P y X C -> brings P (priceOf P y) (Z.to_N X) l R (C l R).
Proof. intro W. exists C. rewrite priceOf_twice, Z2N.id by (pose proof (stands_two W); lia). exact (conj W eq_refl). Qed.
(* A fresh register of size P with the price Y: this price and its gap are AP P + 2 together. *)
Definition freshReg P Y (l R : side) : Q * tape :=
  cfgR l 2 (regP [0%nat] (wFresh P)) (tc t1 *> [S0]^^(Z.to_nat (AP P + 2 - Y)) *> R).
Lemma fresh_stands M Y : let P := S M in (Y <= AP P + 2)%Z -> stands M Y (6 * Z.of_N (LpN P) + 2) (freshReg P Y).
Proof.
  intros P HG. destruct (fresh_word P ltac:(unfold P; lia)) as (_ & NE & L & V). pose proof (AP_fresh P ltac:(unfold P; lia)) as U.
  pose proof (Lp_Z P) as Six. pose proof (LpN_eq P) as SN. pose proof (word_bounds.cellsW_le (wFresh P)) as CB. rewrite L in CB. pose proof (register_climb.Lp_ge P) as LP.
  pose proof (four_pos (S P)) as F5. set (I := (Y - 2 - p4 (S P))%Z).
  assert (Lt : Letters (K1, [0], P, I) (wFresh P) (Z.to_N (AP P + 2 - Y))).
  { split; [exact NE|]. split; [exact L|]. split; [reflexivity|]. unfold Eh. rewrite L. cbn [hv]. unfold I. clear - U HG. lia. }
  destruct (of_word _ _ _ _ _ _ Lt) as (x & Rx & At & Cx).
  { unfold whole, I. cbn [length]. clear - V U Six CB LP F5. lia. }
  pose proof (cl_offset K1 [0] (wFresh P) eq_refl NE) as CC. rewrite L in CC. cbn [tofs hc] in CC.
  exists x, (Z.to_N (AP P + 2 - Y)), 2. split; [exact Rx|]. fold P. split; [|split].
  - intro N. unfold AP in *. fold (wFresh P) in *. clear - V U Six CB LP N. lia.
  - change (clS _ x) with (clS (K1, [0], P, I) x). rewrite Cx. unfold I. clear - V U Six SN HG CC. unfold P in *. lia.
  - intros l R. change (cfgS _ x) with (cfgS (K1, [0], P, I) x). rewrite At. unfold freshReg. rewrite Z_N_nat. reflexivity.
Qed.
(* A register that loses a size is the fresh one of size P, whatever it was, and the lost size raises its price by 6 Lp P + 2. *)
Lemma stands_fresh {P y X C} Y : 1 <= P -> (y + 6 * Z.of_N (LpN P) + 2 = Y)%Z -> (Y <= AP P + 2)%Z -> stands P y X C -> forall l R, C l R -[tm]->* freshReg P Y (ls l [2; Z.to_nat X]) R.
Proof.
  intros HP EY R0 (x & G & n & Rx & Room & Cn & At) l R. rewrite At. unfold freshReg. destruct (fresh_word P HP) as (_ & _ & _ & V).
  pose proof (AP_fresh P HP) as U. pose proof (Lp_Z P) as Six. pose proof (LpN_eq P) as SN. pose proof (fourS (S P)) as F4.
  pose proof (back_cost (S P) ltac:(lia)) as BC. replace (S P - 1) with P in BC by lia.
  unfold priced in *. set (I := (y - 2 - p4 (S (S P)))%Z) in *.
  assert (E : (I + bk (S P) = - (AP P + 2 - Y))%Z) by (unfold bk; replace (S P - 1) with P by lia; unfold I; lia).
  destruct (backoff K1 1 (S P) I x G ltac:(lia) Rx (Room ltac:(unfold AP in R0; lia)) ltac:(lia) l n R) as (X0 & _ & Run & CX & _).
  cbn [tofs] in CX. rewrite E, Z.opp_involutive in Run. replace (S P - 1) with P in Run by lia. replace (Z.to_nat X) with X0; [exact Run|]. unfold I in *. clear - CX Cn. lia.
Qed.
Lemma brings_fresh {P r X l R c} : 1 <= P -> (0 <= r)%Z -> brings P r X l R c -> c -[tm]->* freshReg P (AP P + 2 - r) (ls l (btoks [X])) R.
Proof.
  intros HP R0 (C & W & ->). pose proof (stands_fresh (y := priceOf P r) (AP P + 2 - r) HP ltac:(unfold priceOf; lia) ltac:(lia) W l R) as Run.
  replace (Z.to_nat (Z.of_N X)) with (N.to_nat X) in Run by lia. exact Run.
Qed.
Definition walkS (l : side) (Bs : list N) (a : N) (R : side) : Q * tape :=
  ls l (btoks Bs) {{C}}> [S1] *> [S0]^^(N.to_nat a) *> R.
Lemma walkS_chr l Bs a R k : N.to_nat a = S (S k) -> walkS l Bs a R = sweep_round.CHr l (btoks Bs) (repeat Tp (S k)) R.
Proof. intro E. unfold walkS, sweep_round.CHr. rewrite E, register_cost.rs_rep. reflexivity. Qed.

Definition lev : Type := (list N * option N * option N)%type.
Definition PEof (P : nat) : nat := (2 * P + 4)%nat.
Definition Pnx (P : nat) : nat := (4 * P + 8)%nat.
(* The parts of a row in front of a tape r: the train with its gap, the older word with its gap, and whole rows one behind the other. *)
Definition tapeA (P : nat) (oa : option N) (r : side) : side := match oa with None => r | Some g => train Long P (N.to_nat g) r end.
Definition tapeB (P : nat) (ob : option N) (r : side) : side := match ob with None => r | Some g => WOv (PEof P) *> [S0]^^(N.to_nat g) *> r end.
Fixpoint tapeZ (P : nat) (z : list lev) (Rt : side) : side :=
  match z with
  | [] => Rt
  | (Gs, oa, ob) :: z' => trailR Gs (tapeA P oa (tapeB P ob (tapeZ (Pnx P) z' Rt)))
  end.
Lemma trailR_app oa : forall ob v, trailR (oa ++ ob) v = trailR oa (trailR ob v).
Proof. induction oa as [|G oa IH]; intros ob v; [reflexivity|]. cbn [app trailR]. rewrite IH. reflexivity. Qed.
(* A register that brings r in front of A passes on to B: it comes to size Q and brings x there. The labels on its left, read from the front, are
   the old token and one for each of the gaps gs; the way back leaves these gaps in front of whatever stands behind them. *)
Definition passesTo P r A (gs : list N) Q x B := forall X l c, brings P r X l A c -> exists Y Bs c',
  Y :: Bs = rev (X :: map (fun g => (g + 2)%N) gs) /\ c -[tm]->* c' /\ brings Q x Y (ls l (btoks Bs)) B c'.
Lemma passes_nil P r A : passesTo P r A [] P r A.
Proof. intros X l c C. exists X, (@nil N), c. exact (conj eq_refl (conj (evstep_refl _ _) C)). Qed.
Lemma passes_one P r A g Q x B : (forall X l c, brings P r X l A c -> exists c', c -[tm]->* c' /\ brings Q x (g + 2) (ls l (btoks [X])) B c') ->
  passesTo P r A [g] Q x B.
Proof. intros H X l c C. destruct (H X l c C) as (c' & Run & D). exists (g + 2)%N, [X], c'. exact (conj eq_refl (conj Run D)). Qed.
Lemma passes_app {P r A gs Q x B hs R w C} : passesTo P r A gs Q x B -> passesTo Q x B hs R w C -> passesTo P r A (gs ++ hs) R w C.
Proof.
  intros H K X l c S0'. destruct (H X l c S0') as (Y & Bs & c1 & E & Run & S1'). destruct (K Y _ c1 S1') as (Z & Cs & c2 & F & Go & D).
  exists Z, (Cs ++ Bs), c2. rewrite btoks_app, tape_walk.ls_append. split; [|exact (conj (evstep_trans _ _ _ _ Run Go) D)].
  rewrite app_comm_cons, F, map_app. cbn [rev] in *. rewrite <- app_assoc. cbn [app]. rewrite E, rev_app_distr, app_assoc. reflexivity.
Qed.
Lemma label_two {X Y Bs gs} : (2 <= X)%N -> Y :: Bs = rev (X :: map (fun g => (g + 2)%N) gs) -> (2 <= Y)%N.
Proof.
  intros H E. pose proof (in_eq Y Bs) as I. rewrite E in I. apply in_rev in I. destruct I as [<-|I]; [exact H|]. apply in_map_iff in I. destruct I as (g & <- & _). cbv beta. lia.
Qed.
(* The head goes back over the labels to the left end. *)
Lemma labels_ready gs : forall X Y Bs l v, (2 <= X)%N -> Y :: Bs = rev (X :: map (fun g => (g + 2)%N) gs) ->
  ready (ls l (btoks Bs)) ([S0]^^(N.to_nat (Y - 2)) *> v) -[tm]->* ready l ([S0]^^(N.to_nat (X - 2)) *> trailR gs v).
Proof.
  induction gs as [|g gs IH]; intros X Y Bs l v H E.
  - injection E as -> ->. apply evstep_refl.
  - cbn [map] in E. change (rev (X :: ?a :: ?m)) with (rev (a :: m) ++ [X]) in E. destruct (rev ((g + 2)%N :: _)) as [|Z Cs] eqn:F.
    { apply (f_equal (@length N)) in F. rewrite length_rev in F. discriminate F. }
    injection E as -> ->. rewrite btoks_app, tape_walk.ls_append. eapply evstep_trans; [exact (IH (g + 2)%N _ _ _ v ltac:(lia) (eq_sym F))|].
    rewrite N.add_sub. exact (label_back l X _ H).
Qed.
Lemma walk_ready {X Y Bs gs} l v : (2 <= X)%N -> Y :: Bs = rev (X :: map (fun g => (g + 2)%N) gs) ->
  walkS l Bs Y v -[tm]->* ready l ([S0]^^(N.to_nat (X - 2)) *> trailR gs v).
Proof.
  intros H E. unfold walkS. replace (N.to_nat Y) with (S (S (N.to_nat (Y - 2)))) by (pose proof (label_two H E); lia).
  exact (labels_ready _ _ _ _ l v H E).
Qed.
(* From the toll on the register stays, and the rest of the amount is its fee. *)
Theorem toll_walk P r X l R c : 1 <= P -> (0 <= r - tollL P)%Z -> brings P r X l R c ->
  c -[tm]->+ walkS l [X] (6 * LpN P + 2) (train Long P (N.to_nat (Z.to_N (r - tollL P))) R).
Proof.
  intros HP Hr C. pose proof (toll_nonneg P) as U.
  refine (evstep_progress_trans _ _ _ _ (brings_fresh (r := r) HP ltac:(lia) C) _). unfold walkS.
  replace (N.to_nat (6 * LpN P + 2)) with (S (S (6 * Lp P))) by (rewrite LpN_eq; lia). unfold freshReg. replace (AP P + 2 - (AP P + 2 - r))%Z with r by ring.
  refine (dies false t1 P (or_intror eq_refl) HP _ _ _ R _). lia.
Qed.
Local Open Scope Z_scope.
Definition gapsOf (P : nat) (rs : list Z) : list N := map (fun r => Z.to_N (KR P + 4 - 3 * r)) rs.
Lemma AP_top P : AP P + 10 <= 2 * p4 (S P).
Proof. unfold AP. pose proof (register_size.LpN_Z P). lia. Qed.
Local Open Scope nat_scope.
(* A merge falls through the train of its row at the price 24 X less its charge, X=4^P. The value of the word that it leaves and the gap of its walk
   are linear in its amount; these are the two at the amount 0. *)
Definition PEc (P : nat) : Z := (fall_early.exitV P (S P) (24 * p4 P - 12 * Z.of_nat P - 16) - 8 * Z.of_nat P - 24)%Z.
Definition OGc (P : nat) : Z := (PEc P + 8 * Z.of_N (LpN P) + 11 * Z.of_nat P + 42)%Z.
Lemma OG_PE P : (OGc P - PEc P = 8 * Z.of_N (LpN P) + 11 * Z.of_nat P + 42)%Z.
Proof. unfold OGc. lia. Qed.
(* The value that the price x leaves behind the train of a merge. *)
Definition mergeValue P x := (128 * p4 P * x + PEc P + 4 * Z.of_nat (PEof P) + 8)%Z.
