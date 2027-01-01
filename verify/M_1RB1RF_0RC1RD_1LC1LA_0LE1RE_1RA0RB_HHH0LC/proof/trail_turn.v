(* One turn on a trail: the tokens of one index are answered by the tokens of the next. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require list_read machine_rules price_register row_ascent row_gaps row_merge size_costs size_level sweep_tape tape_walk token_formula
 token_window visit_landing pair_turn level_number.
From L3 Require Import merge_token row_visit.
Import row_visit visit_landing machine_rules sweep_tape size_level list_read price_register row_gaps token_formula token_window pair_turn merge_token
 pair_walk row_ascent.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma firstn_seq94 : forall m s n, (m <= n)%nat -> firstn m (seq s n) = seq s m.
Proof. induction m as [|m IH]; intros s n H; [reflexivity|]. destruct n as [|n]; [lia|]. cbn [seq firstn]. f_equal. apply IH. lia. Qed.
Section T.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation P := (PK ka).
Notation gapT i j := (Z.to_N (tokJ ka i j - 2)).
(* The gaps of a trail in front of the machine: those of the tokens 2 to n+1 of index i, then Gx. *)
Definition GsT (i n : nat) (Gx : N) : list N := map (fun j => gapT i j) (seq 2 n) ++ [Gx].
(* The machine comes back to the front of a trail: the gap of the first token of index a-2, then the others, then R. *)
Definition TrS (a n : nat) (Gx : N) (R : side) (l : side) (cf : Q * tape) : Prop :=
  let i := (a - 2)%nat in
  (1 <= n)%nat /\ expOK i (n + 1) /\ capK ka <= tokJ ka i (n + 1) /\
  cf -[tm]->* ready l ([S0]^^(Z.to_nat (tok1 ka i - 2)) *> trailR (GsT i n Gx) R).
Lemma K14 : KR P + 6 - 3 * price_register.tollL P = 14.
Proof. rewrite (size_costs.KR_R _ (size_costs.regP ka Hk)), (size_costs.UK_R _ (size_costs.regP ka Hk)). ring. Qed.
Lemma TrS_four a n Gx R l cf : TrS a n Gx R l cf -> (4 <= a)%nat.
Proof. clear Hk. intros (N & I & _). unfold expOK in I. lia. Qed.
(* The labels that a walk has written over the tokens are two more than their gaps. *)
Lemma trail_labels i n : ((1 <= n)%nat -> capK ka <= tokJ ka i (n + 1)) -> (2 * n <= i)%nat ->
  blocks ka i n = rev (Z.to_N (tok1 ka i) :: map (fun g => (g + 2)%N) (map (fun j => gapT i j) (seq 2 n))).
Proof.
  intros C E. pose proof (capK_big ka Hk) as Big. unfold blocks, values. cbn [map]. rewrite !map_map. do 2 f_equal. apply map_ext_in. intros j Hj. apply in_seq in Hj.
  pose proof (tokJ_anti ka i j (n + 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). specialize (C ltac:(lia)). lia.
Qed.
(* The walk back over the tokens leaves their gaps. *)
Lemma trail_back i n Gx r l : list_read.fits ka (S i) -> (2 * n <= i)%nat -> ((1 <= n)%nat -> capK ka <= tokJ ka i (n + 1)) ->
  ready (ls l (btoks (blocks ka i n))) ([S0]^^(N.to_nat Gx) *> r) -[tm]->* ready l ([S0]^^(Z.to_nat (tok1 ka i - 2)) *> trailR (GsT i n Gx) r).
Proof.
  intros F E C. pose proof (pair_turn.tok1_ge ka i Hk F) as T1.
  assert (E1 : (Gx + 2)%N :: blocks ka i n = rev (Z.to_N (tok1 ka i) :: map (fun g => (g + 2)%N) (GsT i n Gx)))
    by (unfold GsT; rewrite map_app, app_comm_cons; cbn [map]; rewrite rev_unit, (trail_labels i n C E); reflexivity).
  pose proof (labels_ready _ (Z.to_N (tok1 ka i)) _ _ l r ltac:(lia) E1) as Run. rewrite N.add_sub in Run.
  replace (N.to_nat (Z.to_N (tok1 ka i) - 2)) with (Z.to_nat (tok1 ka i - 2)) in Run by lia. exact Run.
Qed.
(* THE TRAIL IS A ROW. The prices of index i are the old ones and those of index i+2 the new ones. So the register of index i+2 passes u tokens and leaves
   the gaps of its own index, if the last of its tokens there is accepted. *)
Lemma trail_scan i u A : (2 * u <= i)%nat -> capK ka <= tokJ ka (i + 2) (u + 1) ->
  passesTo P (remT ka (i + 2) 2) (trailR (map (fun j => gapT i j) (seq 2 u)) A) (map (fun j => gapT (i + 2) j) (seq 2 u)) P (remT ka (i + 2) (2 + u)) A.
Proof.
  intros I C. assert (G : forall i l, map (fun j => gapT i j) l = gapsOf P (map (remT ka i) l)).
  { intros i' l. unfold gapsOf. rewrite map_map. apply map_ext. intro j. unfold tokJ. f_equal. lia. }
  rewrite !G. apply (row_merge.row_passes P (remT ka i) (remT ka (i + 2)) A ltac:(unfold PK; lia) u 2). intros j J.
  pose proof (tokJ_anti ka (i + 2) j (u + 1) Hk ltac:(lia) ltac:(lia) ltac:(lia)) as Cj. destruct (rem_next ka i j Hk ltac:(lia) ltac:(lia)) as (D & T).
  pose proof (capK_L ka) as CL. assert (KR P = 3 * AP P + 6 * Z.of_N (register_jump.LpN P) + 26) by reflexivity.
  split; [unfold tokJ in *; lia|]. split; [apply (lands_at ka (i + 2) j Hk); [unfold expOK|]; lia|exact T].
Qed.
(* The first token of index i starts the register of index i+2. *)
Lemma trail_start i l T : list_read.fits ka (S (i + 2)) -> exists c,
  ready (residual ka (i + 2) 2 l) ([S0]^^(Z.to_nat (tok1 ka i - 2)) *> T) -[tm]->+ c /\ brings P (remT ka (i + 2) 2) (Z.to_N (tok1 ka (i + 2))) l T c.
Proof.
  intros F. pose proof (tok_div3 ka (i + 2) 2). pose proof (tok2_alg ka i).
  exact (proj2 (pair_turn.pair_turn ka Hk (i + 2) F) (tok1 ka i) (remT ka (i + 2) 2) l T ltac:(lia) (or_introl (rem_nonneg ka (i + 2) 2 Hk ltac:(unfold expOK; lia)))).
Qed.
(* The register of index i+2 goes over the tokens 1 to t+1 of index i to the gap H behind them. *)
Theorem trail_cross i t H l r : list_read.fits ka (i + 4) -> (2 * t < i)%nat -> enables ka (i + 2) t -> (6 * register_jump.LpN P <= H)%N ->
  exists c, arrives ka (i + 2) t H l r c /\ ready (ls (residual ka (i + 2) 2 l) (btoks (blocks ka i t))) ([S0]^^(N.to_nat H) *> r) -[tm]->+ c.
Proof.
  intros F I (E & C) Big. assert (P2 : (2 <= P)%nat) by (unfold PK; lia).
  assert (Fi : list_read.fits ka (S i) /\ list_read.fits ka (S (i + 2))) by (unfold list_read.fits in *; lia).
  assert (C1 : capK ka <= tokJ ka (i + 2) (t + 1)) by (destruct t; [exact C|]; pose proof (tokJ_anti ka (i + 2) (S t + 1) (2 + S t) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)); lia).
  pose proof (lands_at ka _ _ Hk E C) as L.
  destruct (trail_start i l (trailR (GsT i t H) r) (proj2 Fi)) as (c1 & Go & B1).
  unfold GsT in B1. rewrite trailR_app in B1. destruct (trail_scan i t (trailR [H] r) ltac:(lia) C1 _ _ _ B1) as (Y & Bs & c2 & Lab & Pass & C2).
  destruct (meet (H := H) P2 L Big C2) as (D & Con & Run). pose proof (evstep_trans _ _ _ _ Pass Run) as All.
  rewrite <- tape_walk.ls_append, <- btoks_app in All. change ([Y] ++ Bs) with (Y :: Bs) in All.
  rewrite Lab, <- (trail_labels (i + 2) t (fun _ => C1) ltac:(lia)) in All.
  eexists. split; [split; [destruct L; lia|exact (ex_intro _ D (conj Con eq_refl))]|].
  eapply evstep_progress_trans; [apply (trail_back i t H r _ (proj1 Fi) ltac:(lia)); intro T1|exact (progress_evstep_trans _ _ _ _ Go All)].
  pose proof (proj1 (rem_next ka i (t + 1) Hk ltac:(lia) ltac:(lia))). unfold tokJ in *. lia.
Qed.
(* One turn of a trail. The first token starts a register, which goes through the gaps of the trail as through the markers of a row
   and comes to the token m+3 with the landing r. Whatever its turn makes of the gaps there is the rest of the next trail. *)
Theorem trail_turn a n m Gx R g gs B l cf : list_read.fits ka (S a) -> (m < n)%nat ->
  let i := (a - 2)%nat in
  capK ka <= tokJ ka (i + 2) (m + 2) ->
  turnsTo P (remT ka (i + 2) (m + 3)) (trailR (map (fun j => gapT i j) (seq (m + 3) (n - S m)) ++ [Gx]) R) (trailR (g :: gs) B) ->
  TrS a n Gx R (residual ka a 2 l) cf ->
  exists cf', cf -[tm]->+ cf' /\ TrS (a + 2) (m + 1) g (trailR gs B) l cf'.
Proof.
  intros Hfit Hm i Cap Turn HI. pose proof (TrS_four _ _ _ _ _ _ HI) as Ha.
  destruct HI as (Hn1 & In & C & Back). fold i in In, C, Back. unfold expOK in In.
  assert (Ei : a = (i + 2)%nat) by (unfold i; lia). clearbody i. subst a.
  pose proof (pair_turn.tok1_ge ka i Hk ltac:(unfold list_read.fits in *; lia)) as T1.
  replace (m + 3)%nat with (2 + (m + 1))%nat in Turn at 1 by lia.
  replace (m + 2)%nat with (m + 1 + 1)%nat in Cap by lia.
  pose proof (passes_turn (trail_scan i (m + 1) _ ltac:(lia) Cap) Turn) as Scan.
  destruct (trail_start i l (trailR (map (fun j => gapT i j) (seq 2 (m + 1))) (trailR (map (fun j => gapT i j) (seq (m + 3) (n - S m)) ++ [Gx]) R)) Hfit) as (c & Go & C1). pose proof (brings_two C1) as X2. set (X := Z.to_N (tok1 ka (i + 2))) in *.
  pose proof (Scan X l c C1) as Run.
  assert (Row : GsT i n Gx = map (fun j => gapT i j) (seq 2 (m + 1)) ++ map (fun j => gapT i j) (seq (m + 3) (n - S m)) ++ [Gx]).
  { unfold GsT. rewrite app_assoc, <- map_app. replace (m + 3)%nat with (2 + (m + 1))%nat by lia. rewrite <- seq_app. do 3 f_equal. lia. }
  rewrite Row, trailR_app in Back.
  eexists. split; [exact (evstep_progress_trans _ _ _ _ Back (progress_trans _ _ _ _ Go Run))|].
  unfold TrS. replace (i + 2 + 2 - 2)%nat with (i + 2)%nat by lia.
  split; [lia|]. split; [unfold expOK; lia|]. split; [exact Cap|].
  unfold GsT. rewrite trailR_app. replace (N.to_nat (X - 2)) with (Z.to_nat (tok1 ka (i + 2) - 2)) by lia. apply evstep_refl.
Qed.
End T.
