(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith Lia.
From L3 Require lin3d38_level0.
From L3 Require Export b2_to_d1_level2.
From L3 Require Import d18_to_d26_hand r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3s3_vdesc.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c1_entry.
(* Each of the s rounds contributes three cells after accounting for
   the length change. The two final rounds and the shed add 3+3+6. *)
Theorem shed_balance F s X T Y T' c : famOK F -> s <= maxS F ->
  shed_head F X T -> roundT X T = Some (Y,T',c) ->
  usedF F s s + usedEnd F + c + cellsF F s = 3 * s + 12 + (rl Y + tlen T').
Proof.
  intros HF Hs (W & E & <- & <-) H.
  pose proof (usedF_eq F s s HF Hs (le_n _)) as U. rewrite Nat.sub_diag in U.
  destruct (phiF_end F HF) as [e He]. pose proof (roundT_c _ _ _ _ _ He) as A. fold (usedEnd F) in A.
  pose proof (roundT_cells _ _ _ _ _ He) as B. rewrite E in B.
  pose proof (roundT_cells _ _ _ _ _ H) as C. cbn [rl rtl] in B, C.
  unfold cellsF, encF in *. cbn [fst snd] in *. lia.
Qed.
Theorem shed_steps F s n G l r X T Y T' c : famOK F -> s <= maxS F ->
  shed_head F X T -> roundT X T = Some (Y,T',c) -> usedF F s s + usedEnd F + c <= G ->
  cfgR l n (enc (fst (phiF F s))) (tc (snd (phiF F s)) *> [S0]^^G *> r) -[tm]->+
  cfgR (ls l [2; 6 + 3 * s + n]) 2 Y (tc T' *> [S0]^^(G - (usedF F s s + usedEnd F + c)) *> r).
Proof.
  intros HF Hs (W & E & <- & <-) H HG. set (g := G - (usedF F s s + usedEnd F + c)).
  pose proof (shedT_sound l (3 * S s + n) W Y _ T' c ([S0]^^g *> r) H) as H2.
  replace G with (usedF F s s + usedEnd F + (c + g)) at 1 by (unfold g; lia).
  eapply progress_trans; [exact (phi_life_end F s (c + g) l n r HF Hs)|]. rewrite zeros_add, E.
  rewrite lin3d26_debris.shed_base_ls in H2.
  replace (3 + (3 * S s + n)) with (6 + 3 * s + n) in H2 by lia. exact H2.
Qed.
End lin3s3_vdesc.
