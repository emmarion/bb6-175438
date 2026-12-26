From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3c1_entry lin3e136_gap lin3e15_psi lin3e17_any lin3k_phi lin3s7_blk lin3t_round lin3e82_word lin3e107_cfold lin3e51_wakef lin3e138_frz1c lin3e133_frzb lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rearBlock (P : nat) : list ps := blk P (Lp P - 2).
Lemma rearBlock_facts P : 1 <= P -> okG (rearBlock P) /\ length (rearBlock P) = P /\ rearBlock P <> [] /\
  (Ew (rearBlock P) + Z.of_N (cellsW (rearBlock P)) = p4 (S P) - 2 * Z.of_nat P - 7)%Z.
Proof.
  intro Hp. pose proof (Lp_ge5 P Hp) as H5. unfold rearBlock.
  assert (HN : (N.of_nat (Lp P - 2) < LpN P)%N) by (rewrite LpN_eq; lia).
  assert (Hok : okG (blk P (Lp P - 2))) by (rewrite <- blkN_eq; apply blk_okG; exact HN).
  assert (HL : length (blk P (Lp P - 2)) = P) by apply blk_len.
  split; [exact Hok|]. split; [exact HL|]. split; [intro E; rewrite E in HL; cbn in HL; lia|].
  destruct (okG_blk _ Hok) as (Hf & _ & _). pose proof (idx3 _ Hf) as E3. rewrite Ew_Ev, HL in E3.
  rewrite <- blkN_eq in E3 at 1. rewrite idx_blkN in E3 by exact HN. rewrite p4_Lp. lia.
Qed.
Definition joinedWord p X := X ++ pC :: pA :: rearBlock p.
Lemma zero_glue p X : 1<=p -> X<>[] ->
 forall l n r, cfgK KV [0] X l n (fz1L p 0 *> r) =
 cfgK K1 [0] (joinedWord p X) l n r.
Proof.
 intros P N l n r. rewrite <-fz1_L. unfold cfgK.
 change (cfgR l n (regV [0] X) (tc (vtail X) *> fzB p ([S1] *> r)) =
   cfgR l n (regP [0] (joinedWord p X)) (tc tE *> [S1] *> r)).
 unfold cfgR,CHr. rewrite (frozen_V_g0_ident p [0] X _ P N). reflexivity.
Qed.
Lemma zero_cost p X : 1<=p -> X<>[] ->
 cl K1 [0] (joinedWord p X)=cl KV [0] X+length (fz1L p 0).
Proof.
 intros P N. pose proof (conserve_K KV [0] X 0 (fz1L p 0) K1 [0] (joinedWord p X) 0 []
    (fun l r=>eq_ind _ (fun c=>c -[tm]->* cfgK K1 [0] (joinedWord p X) l 0 r)
      (evstep_refl _ _) _ (eq_sym (zero_glue p X P N l 0 r)))) as E.
 cbn [length] in E. lia.
Qed.
