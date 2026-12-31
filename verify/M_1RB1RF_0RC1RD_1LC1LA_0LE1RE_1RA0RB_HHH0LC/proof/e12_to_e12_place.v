(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_d1_level2 b2_to_s3_walk c1_to_s8_bor c3_to_d16_seeds d18_to_d26_hand e9_to_e16_pi r2_to_r6_sym r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

(* THE FALL OF A REGISTER. A fresh register that has room for all its levels
   sheds them one by one and dies. Its stack then returns as a train. *)
Module lin3e12_fall.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry lin3d18_late lin3d14_kappa lin3d25_comp lin3d28_dd lin3d25_train
 lin3d27_death lin3s3_ret lin3s3_vdesc.
Lemma c_deathV : forall l r,
  l <* <[1;1;0;0] {{C}}> [1;0; 0;0;1;1;1;1;1;1;1;1;1;1;1] *> [0]^^36 *> r -[tm]->+
  l {{C}}> [1;0] *> [0]^^31 *> [1;1;1;1;1;1; 0;0;0;0;0;0;1;1;1; 0;1;1;1; 1;1;1] *> r.
Proof. intros l r. cbn [lpow]. es' & l r. Qed.
Local Open Scope nat_scope.
Definition clO (q s : nat) : nat := rl (enc (phiO q s)).
Lemma dsum_dg_le w : dsum (dg w) <= 3 * length w.
Proof. induction w as [|x w IH]; [cbn; lia|]. cbn [dg length]. rewrite lin3d14_kappa.dsum_app. destruct x; cbn [pdig dsum]; lia. Qed.
Lemma clO_le q s : clO q s <= 9 * q + 13.
Proof.
  unfold clO, phiO. pose proof (dsum_dg_le (blk q (Lp q - 1))) as A. pose proof (dsum_dg_le (blk q (s - 1))) as B0.
  pose proof (dsum_dg_le (blk q (s - Lp q - 1))) as C. rewrite !blk_len in *.
  destruct (s =? 0); [|destruct (s <=? Lp q)]; rewrite rl_enc; cbn [dsum length];
    rewrite ?lin3d14_kappa.dsum_app, ?length_app, ?lin3d14_kappa.dg_len', ?blk_len; cbn [dsum length]; lia.
Qed.
(* A level drops as soon as the incoming length pays for the next
   fresh register. This statement counts the tail on both sides. *)
Definition ladder (v:bool) T q := Fam true q (if v then None else Some T).
Definition entry q := 2*Lp q-2.
Definition on_level F s l n G r :=
  let '(X,T) := encF F s in cfgR l n X (tc T *> [S0]^^G *> r).
Lemma drop_level v T p s n G g l r : T=tE \/ T=t1 -> (v=true -> 1<=p) -> s<=2*Lp (S p) ->
  let F:=ladder v T (S p) in let F':=ladder v T p in
  G+cellsF F s=3*s+12+cellsF F' (entry p)+g ->
  on_level F s l n G r -[tm]->* on_level F' (entry p) (ls l [2;6+3*s+n]) 2 g r.
Proof.
  intros HT Hp Hs F F' E.
  set (en:=if v then None else Some T) in *. assert (OK:endingOK en p) by (unfold en;destruct v;[exact (Hp eq_refl)|exact HT]).
  assert (A:famOK F) by (unfold F,ladder;destruct v;[cbn;lia|exact HT]).
  pose proof (Hs:s<=maxS F) as B. pose proof (shed_next en p OK) as J. cbv zeta in J.
  destruct (phiF_step F' OK (2*Lp p-1) ltac:(cbn [F' ladder maxS];pose proof (Lp_pos p);lia)) as [c P].
  replace (2*Lp p-1-1) with (entry p) in P by (unfold entry;lia).
  pose proof (shed_balance F s _ _ _ _ _ A B J P) as L. fold (cellsF F' (entry p)) in L.
  pose proof (shed_steps F s n G l r _ _ _ _ _ A B J P ltac:(lia)) as Run.
  replace (G-(usedF F s s+usedEnd F+c)) with g in Run by lia.
  exact (progress_evstep _ _ _ Run).
Qed.
Theorem drop_O T q s n G g l r : T = tE \/ T = t1 -> 1 <= q -> s <= 2 * Lp q ->
  G + clO q s = 3 * s + 12 + clO (q-1) (2 * Lp (q-1) - 2) + g ->
  cfgR l n (enc (phiO q s)) (tc T *> [S0]^^G *> r) -[tm]->*
  cfgR (ls l [2; 6 + 3 * s + n]) 2 (enc (phiO (q-1) (2 * Lp (q-1) - 2))) (tc T *> [S0]^^g *> r).
Proof.
  intros HT Hq Hs E. replace q with (S (q-1)) in Hs |- * at 1 by lia.
  pose proof (drop_level false T (q-1) s n G g l r HT ltac:(discriminate) Hs) as R.
  replace (S (q-1)) with q in R |- * by lia. apply R.
  unfold ladder,cellsF,encF,entry. cbn [phiF fst snd]. unfold clO in E. lia.
Qed.
(* The blanks that a fresh register needs for the whole fall. *)
Definition Bgap q := 8 * Lp q + 4 * q + 9 - clO q (2 * Lp q - 2).
Lemma Bgap_eq q : Bgap q + clO q (2 * Lp q - 2) = 8 * Lp q + 4 * q + 9.
Proof. unfold Bgap. pose proof (clO_le q (2 * Lp q - 2)). pose proof (lin3d18_late.Lp_ge q). lia. Qed.
Lemma Bgap_Kd q : Z.of_nat (Bgap q) = (Uout q + Kd q)%Z.
Proof.
  induction q as [|p IH]; [reflexivity|]. pose proof (Lp_pos p) as L.
  pose proof (Bgap_eq p) as A. pose proof (Bgap_eq (S p)) as B.
  pose proof (odd_balance p t1 (2 * Lp p - 2) ltac:(lia)) as C.
  pose proof (odd_cells (S p) t1 (2 * Lp (S p) - 2) ltac:(lia)) as D.
  cbn [Kd]. unfold Kturn, Uout, muZ, clO in *. unfold cellsF, encF in *. cbn [phiF fst snd tlen tc length Lp] in *. lia.
Qed.
(* The stack of a register of size q. A vertical register ends at level
   one without emitting its last pair. *)
Fixpoint frames (vertical : bool) (q : nat) : list nat :=
  match q with
  | O => []
  | S p => if vertical && (p =? 0) then [] else frames vertical p ++ [2; 6 * Lp (S p) + 2]
  end.
(* What a register leaves when it has shed all its levels: the word on its stack, and the cells that end its train.
   The register with the ending of kind V stops at level one, the other two at level zero. *)
Definition endW (v : bool) (T : tailT) : word := if v then Wide else match T with tE => Short | _ => Long end.
Definition lastW (v : bool) : list rt := if v then repeat Tp 31 ++ [T0; T0] ++ repeat Tp 5 ++ [T1; T1; T0] else repeat Tp 7.
Definition lastC (v : bool) (T : tailT) : list Sym := if v then [] else cells (endW v T).
Definition closing (v : bool) T := if v then 5 else 9 + tlen T.
(* In the ending of kind V the last digit stands in the tail. This saves four cells. *)
Lemma ladder_cells v T q s : (v = true -> 1 <= q) ->
  cellsF (ladder v T q) s + (if v then 4 else 0) = clO q s + if v then 0 else tlen T.
Proof.
  intro H. unfold ladder, cellsF, encF, clO. destruct v; cbn [phiF fst snd]; [|lia]. unfold phiVO. rewrite phiO_hw.
  assert (E : exists w x, snd (phiVO_hw q s) = w ++ [x]).
  { unfold phiVO_hw. destruct (s =? 0); [|destruct (s <=? Lp q)]; apply blk_split; exact (H eq_refl). }
  destruct E as (w & x & ->). unfold vbody, vtail. cbn [fst snd]. rewrite removelast_snoc, last_snoc, !rl_enc, dg_app.
  cbn [dsum length]. rewrite !lin3d14_kappa.dsum_app, !length_app. destruct x; cbn; lia.
Qed.
Lemma Bgap_cells v T q : (v = true -> 1 <= q) ->
  Bgap q + cellsF (ladder v T q) (entry q) = 8 * Lp q + 4 * q + closing v T.
Proof.
  intro H. pose proof (Bgap_eq q) as A. pose proof (ladder_cells v T q (entry q) H) as C.
  unfold closing, entry in *. destruct v; lia.
Qed.
(* A register dies, whatever its ending is. *)
Theorem dies v T q : T = tE \/ T = t1 -> (v = true -> 1 <= q) -> forall l g r,
  on_level (ladder v T q) (entry q) l 2 (Bgap q + g) r -[tm]->+ CHr l (frames v q) (lastW v) (lastC v T *> [S0]^^g *> r).
Proof.
  intro HT.
  assert (Last : forall l g r, on_level (ladder v T (Nat.b2n v)) (entry (Nat.b2n v)) l 2 (Bgap (Nat.b2n v) + g) r -[tm]->+
    CHr l [] (lastW v) (lastC v T *> [S0]^^g *> r)).
  { intros l g r. unfold on_level. destruct v; cbn [Nat.b2n].
    - pose proof (c_deathV l ([S0]^^g *> r)) as R. exact R.
    - rewrite zeros_add. eapply progress_trans; [exact (roundT_sound _ _ _ _ _ l 2 _ (round_22 [0] T))|].
      destruct HT as [-> | ->]; [exact (lin3w_episodes.death_100_e l [] 3 _)|exact (lin3w_episodes.death_100_1 l [] 3 _)]. }
  induction q as [|q IH]; intros H l g r.
  - destruct v; [specialize (H eq_refl); lia|exact (Last l g r)].
  - cbn [frames]. destruct (v && (q =? 0))%bool eqn:E.
    { apply andb_prop in E as [-> E]. apply Nat.eqb_eq in E as ->. exact (Last l g r). }
    assert (Hq : v = true -> 1 <= q).
    { intros ->. cbn [andb] in E. apply Nat.eqb_neq in E. lia. }
    pose proof (Bgap_cells v T q Hq) as A. pose proof (Bgap_cells v T (S q) H) as C.
    pose proof (Lp_pos (S q)) as P. eapply evstep_progress_trans.
    { apply (drop_level v T q _ _ _ (Bgap q + g)); [exact HT|exact Hq|unfold entry; lia|].
      unfold entry in *. cbn [Lp] in *. lia. }
    eapply progress_evstep_trans; [exact (IH Hq _ g r)|].
    unfold CHr. rewrite lin3w_wipe.ls_append.
    replace (6 + 3 * entry (S q) + 2) with (6 * Lp (S q) + 2) by (unfold entry; lia).
    apply evstep_refl.
Qed.
(* At the end of a walk the machine is ready to read two zeros, then v. *)
Definition stack_result (K : list nat) (W : list rt) (r v : side) :=
  Forall (le 2) K /\ lin3w_wipe.startsPO' W = true /\ returned K (rs (tl0 W) r) = v.
Lemma result_run K W r v l : stack_result K W r v ->
  CHr l K W r -[tm]->* CHr l [] [Tp] v.
Proof.
  intros (HK & HW & <-). unfold CHr. rewrite (lin3w_wipe.rs_tl0r W r HW). apply walk_return. exact HK.
Qed.
(* The last pair [2;t] gives two triples of ones. The previous leading
   gap becomes the first gap of the train. *)
Lemma next_pair K W r z q t : 2 <= t ->
  stack_result K W r ([S0]^^(6 * Lp q) *> trainR (dts q) z) ->
  stack_result (K ++ [2;t]) W r ([S0]^^(t-2) *> trainR (dts (S q)) z).
Proof.
  intros Ht (HK & HW & E). split.
  - apply Forall_app. split; [exact HK|repeat constructor; lia].
  - split; [exact HW|]. rewrite returned_app, E. reflexivity.
Qed.
(* The stack of a dead register returns as its train. *)
Lemma result_dies v T q z : (v = true -> 1 <= q) ->
  stack_result (frames v q) (lastW v) (lastC v T *> z) ([S0]^^(6 * Lp q) *> trainR (dts q) (cells (endW v T) *> z)).
Proof.
  intro H. assert (S0 : let q0 := Nat.b2n v in
    stack_result [] (lastW v) (lastC v T *> z) ([S0]^^(6 * Lp q0) *> trainR (dts q0) (cells (endW v T) *> z))).
  { destruct v; repeat split; constructor. }
  induction q as [|q IH].
  - destruct v; [specialize (H eq_refl); lia|exact S0].
  - cbn [frames]. destruct (v && (q =? 0))%bool eqn:E.
    { apply andb_prop in E as [-> E]. apply Nat.eqb_eq in E as ->. exact S0. }
    assert (Hq : v = true -> 1 <= q).
    { intros ->. cbn [andb] in E. apply Nat.eqb_neq in E. lia. }
    pose proof (next_pair _ _ _ _ _ (6 * Lp (S q) + 2) ltac:(lia) (IH Hq)) as R.
    rewrite Nat.add_sub in R. exact R.
Qed.
Lemma short_pair K W r z p :
  stack_result K W r ([S0]^^(6 * Lp p) *> trainR (dts p) z) ->
  stack_result (K ++ [2;6 * Lp (S p) - 1]) W r ([S0]^^(6 * Lp (S p) - 3) *> trainR (dts (S p)) z).
Proof.
  intro H. pose proof (Lp_pos p). pose proof (next_pair _ _ _ _ _ (6 * Lp (S p) - 1) ltac:(cbn [Lp]; lia) H) as R.
  replace (6 * Lp (S p) - 3) with (6 * Lp (S p) - 1 - 2) by lia. exact R.
Qed.
Theorem free_fall T q l G g r : T = tE \/ T = t1 -> (Z.of_nat G = Uout q + Kd q + Z.of_nat g)%Z ->
  cfgR l 2 (enc (phiO q (2 * Lp q - 2))) (tc T *> [S0]^^G *> r) -[tm]->+
  l {{C}}> [S1;S0;S0] *> openTrain (endW false T) q g r.
Proof.
  intros HT E. pose proof (Bgap_Kd q). replace G with (Bgap q + g) by lia.
  eapply progress_evstep_trans; [exact (dies false T q HT ltac:(discriminate) l g r)|exact (result_run _ _ _ _ l (result_dies false T q _ ltac:(discriminate)))].
Qed.
End lin3e12_fall.

Module lin3e12_place.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d25_train lin3d27_death lin3e9_unit lin3s3_vdesc lin3d28_dd
 lin3c1_entry lin3e12_fall.
(* A register that runs out pays bOf and leaves a fresh one a level below. *)
Theorem level_steps P T s G l0 n r : 1 <= P -> T = tE \/ T = t1 -> (s <= 2 * LpN (S P))%N -> (bOf (S P) s <= G)%N ->
  cfgR l0 n (enc (phiO (S P) (N.to_nat s))) (tc T *> [S0]^^(N.to_nat G) *> r) -[tm]->+
  cfgR (ls l0 [2; 6 + 3 * N.to_nat s + n]) 2 (enc (phiO P (2 * Lp P - 2))) (tc T *> [S0]^^(N.to_nat (G - bOf (S P) s)) *> r).
Proof.
  intros HP HT Hs Hb. destruct (phiF_step (FO P T) HT (2*Lp P-1) ltac:(cbn [maxS];pose proof (Lp_pos P);lia)) as [c E].
  replace (2*Lp P-1-1) with (2*Lp P-2) in E by lia. cbn [encF phiF fst snd] in E.
  destruct (lin3s9_fresh.round_fresh P T HT HP) as (Y & T' & E1). rewrite (lin3e1b_fastphi2.phiONW2_last P), E in E1.
  destruct (lin3s9_fresh.round_fresh P t1 (or_intror eq_refl) HP) as (Y1 & T1 & E2).
  assert (EB : N.to_nat (bOf (S P) s) = usedF (FO (S P) T) (N.to_nat s) (N.to_nat s) + usedEnd (FO (S P) T) + c).
  { unfold bOf, cQ. replace (S P - 1) with P by lia. rewrite E2, usedEnd_O.
    injection E1 as _ _ ->. pose proof (usedFN_eq (FO (S P) t1) (N.to_nat s) (N.to_nat s)) as U. rewrite N2Nat.id in U.
    revert U. unfold usedF, cellsF, encF. cbn [phiF fst snd]. lia. }
  pose proof (shed_next (Some T) P HT) as Head.
  rewrite LpN_eq in Hs.
  pose proof (shed_steps (FO (S P) T) (N.to_nat s) n (N.to_nat G) l0 r _ _ _ _ _ HT ltac:(cbn [maxS]; lia) Head E ltac:(lia)) as Run.
  rewrite <- EB, <- N2Nat.inj_sub in Run. exact Run.
Qed.
Definition level_run P T s G l0 n r HP HT Hs Hb := progress_evstep _ _ _ (level_steps P T s G l0 n r HP HT Hs Hb).
(* Room for a register that runs out, the train it leaves and a gap g. *)
Definition Places (P : nat) (s G g : N) : Prop :=
  (s <= 2 * LpN (S P))%N /\ Z.of_N G = (Z.of_N (bOf (S P) s) + tollL P + Z.of_N g)%Z.
Theorem e12_place P s n G g l0 R : 1 <= P -> Places P s G g ->
  cfgR l0 (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> R) -[tm]->+
  ls l0 [2; 6 + 3 * N.to_nat s + N.to_nat n] {{C}}>
    [S1] *> [S0]^^(6 * Lp P + 2) *> train Long P (N.to_nat g) R.
Proof.
  intros HP (Hs & EG). unfold tollL in EG. pose proof (Uout_nonneg P) as HU.
  pose proof (Kd_nonneg P) as HK.
  eapply evstep_progress_trans; [exact (level_run P t1 s G l0 (N.to_nat n) R HP (or_intror eq_refl) Hs ltac:(lia))|].
  replace (6 * Lp P + 2) with (S (S (6 * Lp P))) by lia.
  apply (free_fall t1); [right; reflexivity|lia].
Qed.
End lin3e12_place.
