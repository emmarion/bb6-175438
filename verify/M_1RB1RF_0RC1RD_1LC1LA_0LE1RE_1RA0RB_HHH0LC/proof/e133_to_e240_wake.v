(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e93_sweep.
From L3 Require Import e17_to_e54_endl r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e133_frzb.
Import lin3r_round lin3t_round lin3k_phi lin3e82_word lin3c1_entry lin3e51_wakef.
Lemma fzr_dg p : 1 <= p -> fzr p = T0 :: enc (dg (blk p (Lp p - 2)) ++ [0]).
Proof.
  intro Hp. pose proof (fzr_eq p) as E. rewrite (top_code 1) in E by (pose proof (Lp_ge5 p Hp); lia).
  injection E as E. exact E.
Qed.
Lemma vtail_cells lo (r : side) : lo <= 2 -> tc (tailOf lo) *> [S1]^^7 *> r = rs (enc [lo; 0; 0]) r.
Proof. intro H. destruct lo as [|[|[|lo]]]; [reflexivity|reflexivity|reflexivity|lia]. Qed.
Theorem frozen_V_g0_ident p Hd X r : 1 <= p -> X <> [] ->
  rs (regV Hd X) (tc (vtail X) *> fzB p r) = rs (regP Hd (X ++ pC :: pA :: blk p (Lp p - 2))) (tc tE *> r).
Proof.
  intros Hp HX. destruct (exists_last HX) as (X0 & x & ->).
  unfold regV, regP, vbody, vtail, fzB. rewrite removelast_snoc, last_snoc, (fzr_dg p Hp).
  assert (Hlo : plo x <= 2) by (destruct x; cbn; lia).
  rewrite (vtail_cells (plo x) _ Hlo).
  replace ((2 :: Hd) ++ dg ((X0 ++ [x]) ++ pC :: pA :: blk p (Lp p - 2)) ++ [0])
    with ((2 :: Hd ++ dg X0 ++ [phi_ x]) ++ [plo x; 0; 0] ++ [1; 0] ++ (dg (blk p (Lp p - 2)) ++ [0])).
  2:{ destruct x; rewrite !dg_app; cbn [dg pdig phi_ plo]; rewrite ?app_nil_r; cbn [app]; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; cbn [app]; reflexivity. }
  rewrite !enc_app, !rs_app. change (T1 :: T0 :: enc (dg (blk p (Lp p - 2))) ++ enc [0]) with (enc [1; 0] ++ enc (dg (blk p (Lp p - 2))) ++ enc [0]).
  rewrite !rs_app. reflexivity.
Qed.
End lin3e133_frzb.
