(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e21_to_e196_balance e77_to_e98_inst e83_to_e105_model e89_to_e701_range.
From L3 Require Import lin3e94_trunc lin3e108_l1s e210_to_e690_price e89_to_e493_accept d0_to_e18_cycle.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e94_end.
Import lin3b2_rle lin3e13_turn lin3e9_inv lin3e83_law lin3e20_asc lin3e9_ret lin3e20_zone lin3e89_tokj lin3e92_crossz lin3e221_blocks.
Local Open Scope Z_scope.
Section E.
Variables (ka nn : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hfit : lin3e78_old.fits ka nn.
Theorem trs_chr n Gx R l cf :
  let i := (nn - 2)%nat in
  TrS ka nn n Gx R l cf ->
  cf -[lin3r_rules.tm]->* ready l ([S0]^^(Z.to_nat (tok1 ka i - 2)) *> trailR (GsT ka i n Gx) (den R 0inf)).
Proof.
  intros i (Hn1 & V & C & ->). fold i in V, C |- *.
  pose proof (valOK_i ka Hk i (n + 1) ltac:(lia) V) as In. pose proof (capK_big ka Hk) as Big.
  pose proof (lin3e115_e2.tok1_ge ka i Hk ltac:(unfold i, lin3e78_old.fits in *; lia)) as T1.
  assert (GT : ge2 (blocks ka i n)).
  { apply Forall_rev. cbn [map values]. constructor; [lia|]. apply Forall_map, Forall_map, Forall_forall. intros j Hj. apply in_seq in Hj.
    pose proof (tokJ_anti ka i j (n + 1) ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
  pose proof (walk_labels _ l ([S0]^^(N.to_nat Gx) *> den R 0inf) GT) as Run.
  change (gapsR (blocks ka i n) ?v) with (gapsR (rev (Z.to_N (tok1 ka i) :: map Z.to_N (map (tokJ ka i) (seq 2 n)))) v) in Run.
  rewrite gapsR_trail, !map_map in Run. unfold GsT. rewrite trailR_app, trailR_one.
  replace (N.to_nat (Z.to_N (tok1 ka i) - 2)) with (Z.to_nat (tok1 ka i - 2)) in Run by lia.
  replace (map (fun j => Z.to_N (tokJ ka i j - 2)) (seq 2 n)) with (map (fun j => (Z.to_N (tokJ ka i j) - 2)%N) (seq 2 n)) by (apply map_ext; intro j; lia).
  exact Run.
Qed.
End E.
End lin3e94_end.

Module lin3e109_gh.
Import lin3b2_rle lin3e35_kap lin3e36_res lin3e83_law lin3e94_end lin3e9_inv lin3c3_marker lin3e109_cst.
Local Open Scope Z_scope.
Section G.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation nn := (listEnd ka).
Notation P0 := (P0K ka).
Notation i := (nn - 2)%nat.
(* what the first gap leaves behind it: the other gaps of the trail, then Gx *)
Definition lead (n : nat) (Gx : N) : list N := map (fun j => Z.to_N (tokJ ka i j - 2)) (seq 3 (n - 1)) ++ [Gx].
Definition rrOf (n : nat) (Gx : N) (R : list run) : side := trailR (lead n Gx) (den R 0inf).
Theorem trs_shape n Gx R l cf :
  0 <= gOf ka -> 2 <= hOf ka ->
  TrS ka nn n Gx R l cf ->
  cf -[lin3r_rules.tm]->* lin3e13_turn.ready l
    ([S0]^^(2 * N.to_nat (GK ka nn) + 9 * P0 + 25 + Z.to_nat (gOf ka)) *>
      mk6 *> [S0]^^(Z.to_nat (hOf ka)) *> rrOf n Gx R).
Proof.
  intros Hg Hh HI. pose proof (proj1 HI) as Hn1.
  pose proof (trs_chr ka nn Hk (lin3e78_old.last_fits ka Hk) n Gx R l cf HI) as Run. cbv zeta in Run.
  replace (tok1 ka i - 2) with (Z.of_nat (2 * N.to_nat (GK ka nn) + 9 * P0 + 25 + Z.to_nat (gOf ka))) in Run by (unfold gOf in *; lia).
  rewrite Nat2Z.id in Run. unfold GsT in Run. replace n with (S (n - 1)) in Run at 1 by lia.
  cbn [seq map app trailR] in Run. rewrite Z_N_nat in Run. exact Run.
Qed.
End G.
End lin3e109_gh.
