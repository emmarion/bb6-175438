From L3 Require Import b2_to_d1_level2 b2_to_s3_walk b2_to_s4_sim c1_to_s8_bor d25_to_s5_absorb e0_to_e0_fastphi e1b_to_e1b_sim8 e4_to_s17_fast
 m3_to_s6_dd r_to_t_count.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62.
From L3 Require lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3b2_sim lin3z09_word.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3b2_rle lin3b2_sim lin3b2_dec lin3b2_fast lin3e0_sim7 lin3s11_frame lin3s9_fresh lin3s9_uo
 lin3z09_word.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
(* writing the tape register in linear time with small constants.
   regR Dg T = rle_cells (S0 :: flat (enc Dg) ++ tc T) *)

(* ---------- writing ---------- *)
Fixpoint goD (Dg : list nat) (R : list run) : list run :=
  match Dg with
  | [] => R
  | d :: D1 => let r := goD D1 R in
    let r1 := match r with (S1, k) :: r' => (S1, (k + 3)%N) :: r' | _ => (S1, 3%N) :: r end in
    match d with O => r1 | _ => (S0, N.of_nat d) :: r1 end
  end.
Definition regR (Dg : list nat) (T : tailT) : list run := pushc S0 (goD Dg (rle_cells (tc T))).
Lemma cells_dt d cs : flat (dt d) ++ cs = repeat S0 d ++ S1 :: S1 :: S1 :: cs.
Proof.
  destruct d as [|k]; [reflexivity|]. cbn [dt]. unfold flat. rewrite flat_map_app. change (S k) with (1 + k)%nat. rewrite <- !app_assoc.
  induction k as [|k IH]; [reflexivity|]. cbn [repeat flat_map rc app]. cbn [repeat flat_map rc app] in IH. rewrite IH. reflexivity.
Qed.
Lemma push111 R : pushc S1 (pushc S1 (pushc S1 R)) = match R with (S1, k) :: r' => (S1, (k + 3)%N) :: r' | _ => (S1, 3%N) :: R end.
Proof. destruct R as [|[[] k] r]; [reflexivity|reflexivity|]. cbn [pushc sym_eqb]. do 2 f_equal; try lia. Qed.
Lemma rle0 d k r : forall cs, rle_cells cs = (S1, k) :: r ->
  rle_cells (repeat S0 d ++ cs) = match d with O => (S1, k) :: r | _ => (S0, N.of_nat d) :: (S1, k) :: r end.
Proof.
  intros cs E. induction d as [|d IH]; [exact E|]. cbn [repeat app rle_cells]. rewrite IH. destruct d as [|d]; [reflexivity|].
  cbn [pushc sym_eqb]. do 2 f_equal; try lia.
Qed.
Lemma goD_eq cs : forall Dg, goD Dg (rle_cells cs) = rle_cells (flat (enc Dg) ++ cs).
Proof.
  induction Dg as [|d D1 IH]; [reflexivity|]. cbn [goD enc]. unfold flat. rewrite flat_map_app. fold (flat (dt d)). fold (flat (enc D1)).
  rewrite <- app_assoc, cells_dt, IH. cbv zeta.
  set (R := rle_cells (flat (enc D1) ++ cs)).
  assert (E : rle_cells (S1 :: S1 :: S1 :: flat (enc D1) ++ cs) = match R with (S1, k) :: r' => (S1, (k + 3)%N) :: r' | _ => (S1, 3%N) :: R end)
    by (cbn [rle_cells]; fold R; apply push111).
  destruct R as [|[[] k] r]; rewrite (rle0 d _ _ _ E); destruct d; reflexivity.
Qed.
Theorem regR_eq Dg T : regR Dg T = rle_cells (S0 :: flat (enc Dg) ++ tc T).
Proof. unfold regR. rewrite goD_eq. reflexivity. Qed.
Definition outY (L0 : list run) (n : N) (Dg : list nat) (T : tailT) (R2 : list run) : rcfg :=
  (C, (S0, 2%N) :: (S1, n) :: L0, S1, regR Dg T ++ R2).
Lemma outY_eq L0 n Dg T R2 : outY L0 n Dg T R2 = lm_out L0 n (enc Dg) T R2.
Proof. unfold outY, lm_out. rewrite regR_eq. reflexivity. Qed.

(* ---------- division by 3 ---------- *)
Local Open Scope N_scope.
Definition db0 (q : N) : N := match q with N0 => N0 | Npos p => Npos (xO p) end.
Definition db1 (q : N) : N := match q with N0 => 1 | Npos p => Npos (xI p) end.
Fixpoint d3 (p : positive) : N * N :=
  match p with
  | xH => (0, 1)
  | xO p' => let '(q, r) := d3 p' in match r with N0 => (db0 q, 0) | Npos xH => (db0 q, 2) | _ => (db1 q, 1) end
  | xI p' => let '(q, r) := d3 p' in match r with N0 => (db0 q, 1) | Npos xH => (db1 q, 0) | _ => (db1 q, 2) end
  end.
Lemma db0_ok q : db0 q = 2 * q. Proof. destruct q; reflexivity. Qed.
Lemma db1_ok q : db1 q = 2 * q + 1. Proof. destruct q; reflexivity. Qed.
Lemma d3_ok p : let '(q, r) := d3 p in Npos p = 3 * q + r /\ (r = 0 \/ r = 1 \/ r = 2).
Proof.
  induction p as [p IH|p IH|]; [| |cbn; lia]; cbn [d3]; destruct (d3 p) as [q r]; destruct IH as [E [-> |[-> | ->]]]; rewrite ?db0_ok, ?db1_ok; lia.
Qed.
Definition dv3 (n : N) : N := match n with N0 => 0 | Npos p => fst (d3 p) end.
Lemma dv3_eq n : dv3 n = n / 3.
Proof.
  destruct n as [|p]; [reflexivity|]. pose proof (d3_ok p) as H. unfold dv3. destruct (d3 p) as [q r]. destruct H as [E Hr]. cbn [fst].
  apply (N.div_unique _ _ q r); lia.
Qed.
