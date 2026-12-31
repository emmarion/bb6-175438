From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle landing e108_to_xv8_fall e12_to_e12_place e210_to_e690_price e21_to_e196_balance
 e35_to_e702_origin e37_to_e127_toti e83_to_e105_model e89_to_e493_accept e89_to_e701_range e9_to_e16_pi lin3e24_end.
Import ListNotations.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3b2_rle lin3e13_turn lin3e35_kap lin3e451_pairs lin3e35_wok lin3e35_cst lin3e9_unit
 lin3e9_inv lin3e9_ret lin3e12_place lin3e20_asc lin3e20_zone lin3e37_lean lin3e83_law lin3e89_tokj lin3e92_inv lin3e92_crossz lin3e108_end
 lin3e221_blocks lin3e484_pre lin3e494_follow.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma firstn_seq94 : forall m s n, (m <= n)%nat -> firstn m (seq s n) = seq s m.
Proof. induction m as [|m IH]; intros s n H; [reflexivity|]. destruct n as [|n]; [lia|]. cbn [seq firstn]. f_equal. apply IH. lia. Qed.
Lemma skipn_seq94 : forall m s n, skipn m (seq s n) = seq (s + m) (n - m).
Proof.
  induction m as [|m IH]; intros s n; [cbn [skipn]; f_equal; lia|]. destruct n as [|n]; [reflexivity|].
  cbn [seq skipn]. rewrite IH. f_equal; lia.
Qed.
(* What an arrival leaves when it is back at the entry x. *)
Lemma end24_walk P s n G X Bs x b Rr : End24 [] P s n G X (Bs ++ [x]) b Rr ->
  forall l, Arr l [] P s n G X -[tm]->+ ready (ls l (btoks [x])) (gapsR Bs ([S0]^^(N.to_nat (b - 2)) *> den Rr 0inf)).
Proof.
  intros H l. destruct (end24_run l [] _ _ _ _ _ _ _ _ H (Forall_nil _)) as (Run & HB & Hb). apply Forall_app in HB.
  eapply progress_evstep_trans; [exact Run|]. rewrite <- Walk_ls. exact (walk_ready _ _ _ _ (proj1 HB) Hb).
Qed.
Section T.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation P := (PK ka).
Notation gapT i j := (Z.to_N (tokJ ka i j - 2)).
Definition obj : Type := (N * list N)%type.
Definition objT (i n m : nat) (Gx : N) : obj :=
  (Z.to_N ((14 - tokJ ka (i + 2) (m + 3)) / 3), map (fun j => Z.to_N (tokJ ka i j - 2)) (seq (m + 3) (n - S m)) ++ [Gx]).
(* The head stands behind the n+1 tokens of index a-2, with the gap Gx and R behind it. *)
Definition TrS (a n : nat) (Gx : N) (R : list run) (l : side) (cf : Q * tape) : Prop :=
  let i := (a - 2)%nat in
  (1 <= n)%nat /\ valOK ka i (n + 1) /\ capK ka <= tokJ ka i (n + 1) /\
  cf = ready (ls l (btoks (blocks ka i n))) ([S0]^^(N.to_nat Gx) *> den R 0inf).
Lemma K14 : KKv ka + 6 - 3 * UKKv ka = 14.
Proof. rewrite (KR_K ka Hk), (UK_K ka Hk). ring. Qed.
Lemma TrS_exp a n Gx R l cf : TrS a n Gx R l cf -> (4 <= a)%nat /\ expOK (a - 2) (n + 1).
Proof. intros (N & V & _). split; [unfold valOK in V; lia|exact (valOKh_exp ka Hk _ _ V)]. Qed.
Lemma lands_at i j : valOK ka i j -> capK ka <= tokJ ka i j -> Lands P (remT ka i j).
Proof.
  intros V C. pose proof (h_bd ka Hk). pose proof (P_l ka). pose proof (LpN_lin (ka - 1)). fold (lK ka) in *.
  pose proof (root_lands ka P (remT ka i j) Hk ltac:(lia) (remT_resH ka Hk i j V)) as L. cbv zeta in L. rewrite Z.sub_simpl_r in L.
  exact (L (remT_range ka Hk i j (valOKh_exp ka Hk i j V) C)).
Qed.
Lemma blocks_split i m n : (m < n)%nat ->
  blocks ka i n = rev (map (fun j => Z.to_N (tokJ ka i j)) (seq (m + 2) (n - m))) ++ blocks ka i m.
Proof.
  intro H. unfold blocks, values. rewrite <- rev_app_distr. f_equal. cbn [map app]. f_equal.
  replace n with (m + (n - m))%nat at 1 by lia. rewrite seq_app, !map_app, !map_map. replace (2 + m)%nat with (m + 2)%nat by lia. reflexivity.
Qed.
Lemma tokens_ge2 i m n : capK ka <= tokJ ka i (n + 1) -> (2 * (n + 1) + 1 <= i)%nat ->
  ge2 (rev (map (fun j => Z.to_N (tokJ ka i j)) (seq (m + 2) (n - m)))).
Proof.
  intros C In. pose proof (capK_big ka Hk) as Big. apply Forall_rev, Forall_map, Forall_forall. intros j Hj. apply in_seq in Hj.
  pose proof (tokJ_anti ka i j (n + 1) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.
(* The walk over the last tokens of a trail leaves their gaps, then Gx. *)
Lemma trail_gaps i m n Gx R : (m < n)%nat ->
  gapsR (rev (map (fun j => Z.to_N (tokJ ka i j)) (seq (m + 2) (n - m)))) ([S0]^^(N.to_nat Gx) *> den R 0inf) =
    [S0]^^(N.to_nat (gapT i (m + 2))) *> den (trailRuns (map (fun j => gapT i j) (seq (m + 3) (n - S m)) ++ [Gx]) R) 0inf.
Proof.
  intro H. replace (n - m)%nat with (S (n - S m)) by lia. cbn [seq map]. replace (S (m + 2)) with (m + 3)%nat by lia.
  rewrite gapsR_trail, trailRuns_den, trailR_app, trailR_one, map_map.
  replace (N.to_nat (Z.to_N (tokJ ka i (m + 2)) - 2)) with (N.to_nat (gapT i (m + 2))) by lia.
  f_equal. f_equal. apply map_ext. intro j. lia.
Qed.
(* One turn of a trail. The first m+1 tokens are answered by m+1 new ones, and the machine stands with the
   register s in front of the last gap. Whatever it does with this gap, the walk back closes the next trail. *)
Theorem trail_turn a n m Gx R l cf : lin3e78_old.fits ka (S a) -> (m < n)%nat ->
  let i := (a - 2)%nat in
  capK ka <= tokJ ka (i + 2) (m + 2) ->
  TrS a n Gx R (residual ka a 2 l) cf ->
  exists s k G, (s <= 2 * LpN (S P))%N /\ (bOf (S P) s <= G)%N /\ Z.of_N (G - bOf (S P) s) = remT ka (i + 2) (m + 3) /\
    forall Gx2 R2,
      (forall l0, Arr l0 [] P s k G (den (trailRuns (map (fun j => gapT i j) (seq (m + 3) (n - S m)) ++ [Gx]) R) 0inf) -[tm]->+
        ready (ls l0 (btoks [6 + 3 * s + k]%N)) ([S0]^^(N.to_nat Gx2) *> den R2 0inf)) ->
      exists cf', cf -[tm]->+ cf' /\ TrS (a + 2) (m + 1) Gx2 R2 l cf'.
Proof.
  intros Hfit Hm i Cap HI. pose proof (proj1 (TrS_exp _ _ _ _ _ _ HI)) as Ha.
  destruct HI as (Hn1 & V & C & ->). fold i in V, C |- *.
  assert (V' : valOK ka (i + 2) (2 + m)) by (unfold valOK in *; lia).
  assert (Ei : (i + 2)%nat = a%nat) by (unfold i; lia).
  pose proof (valOK_i ka Hk (i + 2) (2 + m) ltac:(lia) V') as I.
  pose proof (valOK_i ka Hk i (n + 1) ltac:(lia) V) as In.
  pose proof (tokJ_anti ka i (m + 2) (n + 1) ltac:(lia) ltac:(lia) ltac:(lia)) as Up. pose proof (capK_big ka Hk) as Big.
  replace (m + 2)%nat with (2 + m)%nat in Cap by lia.
  assert (T1 : 6 <= tok1 ka i) by (apply (lin3e115_e2.tok1_ge ka i Hk); unfold i, lin3e78_old.fits in *; lia).
  assert (Up2 : forall j, (2 <= j <= 2 + m)%nat -> capK ka <= tokJ ka (i + 2) j).
  { intros j Hj. pose proof (tokJ_anti ka (i + 2) j (2 + m) ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
  pose proof (capK_L ka Hk) as CL. pose proof (six_wide P ltac:(unfold PK; lia)) as SW.
  pose proof (walk_labels _ (ls (residual ka a 2 l) (btoks (blocks ka i m))) ([S0]^^(N.to_nat Gx) *> den R 0inf) (tokens_ge2 i m n C In)) as Back.
  rewrite (trail_gaps i m n Gx R Hm) in Back. rewrite (blocks_split i m n Hm), btoks_app, lin3w_wipe.ls_append.
  set (X := den (trailRuns _ R) 0inf) in *.
  destruct (follow_blocks ka i m l (gapT i (m + 2)) X Hk ltac:(lia) ltac:(lia)
    (fun j Hj => conj (Up2 j Hj) (lands_at (i + 2) j ltac:(unfold valOK in *; lia) (Up2 j Hj))) ltac:(lia)
    ltac:(intro v; unfold before_child; pose proof (pay_first ka i Hk ltac:(lia)) as Pay; rewrite Ei in Pay |- *;
          exact (wipe_at ka a _ _ l v Hk Hfit Pay))) as (cf' & (Z & s & k & G & (S1 & _ & V1 & E) & ->) & Run).
  destruct (next_gap ka i (2 + m) Hk ltac:(lia) ltac:(lia)) as (_ & NG).
  pose proof (tok_div3 ka Hk (i + 2) (2 + m) (valOKh_exp ka Hk _ _ V')) as T3.
  pose proof (rem_nonneg ka (i + 2) (S (2 + m)) Hk ltac:(unfold valOK, expOK in *; lia)) as Z3.
  replace (m + 3)%nat with (S (2 + m)) by lia. replace (m + 2)%nat with (2 + m)%nat in * by lia.
  exists s, k, G. split; [exact S1|]. split; [lia|]. split; [lia|].
  intros Gx2 R2 Run2. rewrite Ei in Run at 1.
  eexists. split.
  { eapply evstep_progress_trans; [exact Back|]. exact (progress_trans _ _ _ _ Run (Run2 (ls l (btoks (blocks ka (i + 2) m))))). }
  unfold TrS. replace (a + 2 - 2)%nat with (i + 2)%nat by lia. replace (m + 1 + 1)%nat with (2 + m)%nat by lia.
  split; [lia|]. split; [exact V'|]. split; [exact Cap|]. rewrite <- lin3w_wipe.ls_append.
  replace (m + 1)%nat with (S m) by lia. rewrite more_block. replace (6 + 3 * s + k)%N with (Z.to_N (tokJ ka (i + 2) (2 + m))) by lia. reflexivity.
Qed.
Theorem trunc_step a n m Gx R lb cf : lin3e78_old.fits ka (S a) -> (1 <= m < n)%nat ->
  let i := (a - 2)%nat in
  capK ka <= tokJ ka (i + 2) (m + 2) -> tokJ ka (i + 2) (m + 3) <= 14 ->
  TrS a n Gx R (residual ka a 2 lb) cf ->
  exists cf', cf -[tm]->+ cf' /\ TrS (a + 2) (m + 1) (L6K ka)
    (runsA (PK ka) (Some (fst (objT i n m Gx))) (trailRuns (snd (objT i n m Gx)) R)) lb cf'.
Proof.
  intros Hfit Hm i Cap Low HI. destruct (TrS_exp _ _ _ _ _ _ HI) as [Ha He]. fold i in He.
  destruct (trail_turn a n m Gx R lb cf Hfit ltac:(lia) Cap HI) as (s & k & G & Hs & Hb & EG & Next).
  fold i in Hb, EG, Next.
  assert (HP : (1 <= P)%nat) by (unfold PK; lia).
  pose proof (tok_div3 ka Hk (i + 2) (m + 3) ltac:(unfold expOK in *; lia)) as D3. pose proof (KR_UKg P HP) as EK.
  assert (Eg : remT ka (i + 2) (m + 3) = UKg P + Z.of_N (fst (objT i n m Gx))) by (unfold objT; cbn [fst]; lia).
  assert (Pl : Places P s G (fst (objT i n m Gx))) by (split; [exact Hs|]; clear - Hb EG Eg; unfold UKg in *; lia).
  pose proof (end24_walk P s k _ _ [] _ _ _ (E_place [] P s k _ (fst (objT i n m Gx)) (trailRuns (snd (objT i n m Gx)) R) HP Pl)) as Run.
  replace (N.to_nat (N.of_nat (6 * Lp P + 2) - 2)) with (N.to_nat (L6K ka)) in Run by (rewrite LpN_eq; unfold PK; lia).
  exact (Next _ _ Run).
Qed.
End T.
