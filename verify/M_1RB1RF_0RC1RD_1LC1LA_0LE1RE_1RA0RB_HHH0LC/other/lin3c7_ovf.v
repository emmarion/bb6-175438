From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_episodes.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3c0_closure.
From Coq Require Import List Arith Lia.
Import ListNotations.
Definition WS (K : list nat) (os : list (nat * obj)) : Q * tape := CHr 0inf K [Tp] (objR os).
Definition fwp (A : list nat) : list rt := lin3w_episodes.fw A [Tp].
Definition XP := lin3w_episodes.XP.
Definition LEst (os : list (nat * obj)) : Q * tape := Mst [] 156 XP t1 os.
Lemma last_split (A : list nat) : A <> [] -> A = removelast A ++ [last A O].
Proof. intro H. apply app_removelast_last. exact H. Qed.
Lemma WS_train A os : A <> [] -> Forall (le 2) A -> LEMIN <= last A O ->
  WS A os -[tm]->+ LEst ((last A O - 220, Obj 3 (tl0 (fwp (removelast A))) tE) :: os).
Proof.
  intros HA HF Ht. set (t := last A O) in *. unfold NBOT, LEMIN in *.
  assert (HF' : Forall (le 2) (removelast A)).
  { rewrite (last_split A HA) in HF. apply Forall_app in HF. tauto. }
  pose proof (lin3w_episodes.stack_to_leftend_P (removelast A) t [Tp] (objR os) HF' eq_refl ltac:(unfold LEMIN in Ht; lia)) as H.
  assert (Heq : [1] *> [0]^^(t - 221) *> rs (T1 :: tl0 (lin3w_episodes.fw (removelast A) [Tp])) (objR os) =
     tc t1 *> objR ((t - 220, Obj 3 (tl0 (fwp (removelast A))) tE) :: os)).
  { replace (t - 220) with (S (t - 221)) by lia. cbn [objR tc rs rc Str_app app lpow].
    rewrite (zeros_snoc (t - 221)). reflexivity. }
  rewrite Heq in H.
  unfold WS. replace A with (removelast A ++ [t]) at 1 by (symmetry; apply last_split; exact HA).
  exact H.
Qed.
