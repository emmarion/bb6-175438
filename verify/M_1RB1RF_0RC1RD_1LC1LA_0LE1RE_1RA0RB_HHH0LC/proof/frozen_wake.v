(* A K1 register in front of a frozen word with no blank or two between them wakes the word. *)
From L3 Require frozen_v digit_pass.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Lia List Arith NArith ZArith Bool.
Import machine_rules sweep_tape sweep_round register_round digit_pass frozen_v.
Import ListNotations.
Local Open Scope nat_scope.
Lemma c_k12 : forall l r, l <* <[S1;S1;S0] {{B}}> [S1;S1;S0;S1;S1;S1;S1;S1;S1] *> r -[tm]->* l {{C}}> [S1;S0;S0;S1;S1;S1;S0;S0;S1;S1;S1;S1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma k12_contact l K r : CBr l (2 :: K) [] ([S1;S1;S0;S1;S1;S1;S1;S1;S1] *> r) -[tm]->* CHr l K [T1; Tp; T1] ([S1] *> r).
Proof. unfold CBr, CHr. cbn [ls rs rc lpow Str_app app]. exact (c_k12 (ls l K) r). Qed.
Section Contact.
Variable Y : list rt.
Lemma k12_stack K l m r : CBr (base l m) (sk K) [] ([S1] *> fzV Y r) -[tm]->* cfgR l m (enc (inc_head (rev K ++ [0; 0; 2]))) (tc t1 *> rs (T1 :: Y) r).
Proof.
  unfold fzV. change ([S1] *> [S1]^^7 *> rs (T1 :: T0 :: T1 :: Y) r) with (rs [T0; T0] ([S1;S1;S0;S1;S1;S1;S1;S1;S1] *> rs (T1 :: Y) r)).
  eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply st_T0r|]. eapply evstep_trans; [apply k12_contact|].
  pose proof (walk_back (0 :: K) 0 [2] (base l m) (tc t1 *> rs (T1 :: Y) r)) as Q. cbn [rev] in Q. rewrite <- app_assoc in Q. exact Q.
Qed.
Lemma frz_contact e D b K3 l n r : e <= 1 -> dsc [] D = DEnd (0 :: b :: K3) ->
  cfgR l n (enc (2 :: D)) (tc t1 *> [S0]^^(2 * e) *> fzV Y r) -[tm]->+
  cfgR l (3 + n) (enc (2 :: (rev K3 ++ [e + b; e; 0; 0]) ++ [2])) (tc t1 *> rs (T1 :: Y) r).
Proof.
  intros He HS. apply (touch_walk _ _ _ _ _ _ HS).
  destruct e as [|[|e]]; [| |lia]; cbn [Nat.mul Nat.add].
  - pose proof (k12_stack (0 :: b :: K3 ++ [1]) l (3 + n) r) as Q. cbn [rev] in Q. rewrite rev_app_distr, <- !app_assoc in Q. rewrite <- app_assoc. exact Q.
  - eapply evstep_trans; [apply (st_merge1 (base l (3 + n)) (sk (K3 ++ [1])) (2 + b))|].
    pose proof (k12_stack (1 :: S b :: K3 ++ [1]) l (3 + n) r) as Q. cbn [rev] in Q. rewrite rev_app_distr, <- !app_assoc in Q. rewrite <- app_assoc. exact Q.
Qed.
End Contact.
