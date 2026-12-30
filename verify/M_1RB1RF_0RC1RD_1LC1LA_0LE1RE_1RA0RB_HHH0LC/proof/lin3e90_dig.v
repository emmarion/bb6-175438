From L3 Require Import r_to_t_count.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Lia List Arith ZArith Bool.
From L3 Require lin3r_rules lin3r_round lin3k_phi.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Inductive dres := DTurn (D' : list nat) | DEnd (K : list nat) | DFail.
Fixpoint dsc (K D : list nat) : dres :=
  match D with
  | [] => DEnd K
  | d :: D' =>
    if d <=? 1 then dsc (d :: K) D' else
    match K with
    | p :: K' =>
      if 1 <=? p then DTurn (rev K' ++ (p - 1) :: (d - 2) :: D')
      else match K' with
           | pp :: K'' => if d <=? 3 then dsc ((d - 2) :: 1 :: S pp :: K'') D'
                          else DTurn (rev K'' ++ S pp :: 0 :: (d - 4) :: D')
           | [] => DFail
           end
    | [] => DFail
    end
  end.
Definition dround (D : list nat) : option (list nat * nat) :=
  match dsc [] D with
  | DTurn D' => Some (D', 0)
  | DEnd (S f :: K) => Some (rev (f :: K), 2)
  | DEnd (0 :: b :: K) => Some (rev (0 :: S b :: K), 4)
  | _ => None
  end.
Definition stkL (K : list nat) : list nat := map (fun x => 2 + x) K ++ [3].
Lemma stkL_stk K : stkL K = stk (1 :: rev K).
Proof.
  unfold stkL, stk. cbn [map rev]. rewrite map_rev, rev_involutive. f_equal.
  apply map_ext. intro a. lia.
Qed.
Lemma touch_walk D K l n R c : sweepE [3] (enc D) = End (stkL K) -> CBr (base l (3 + n)) (stkL K) [] R -[tm]->* c -> cfgR l n (enc (2 :: D)) R -[tm]->+ c.
Proof.
  intros HS W. eapply progress_evstep_trans; [exact (st_gadgetr l n (enc D) R)|]. eapply evstep_trans; [exact (sweepE_end _ _ _ _ _ HS)|exact W].
Qed.
Lemma walk_stkL K W : nz W = true -> walk (stkL K) W = Some (enc (2 :: rev K) ++ tl0 W).
Proof. intro H. rewrite stkL_stk, walk_stk by (discriminate || exact H). reflexivity. Qed.
Lemma walk_turn K p R Dr : R = enc Dr -> walk (stkL K) (repeat Tp p ++ T1 :: R) = Some (enc (2 :: rev K ++ p :: Dr)).
Proof.
  intros ->. replace (repeat Tp p ++ T1 :: enc Dr) with (dt (S p) ++ enc Dr) by (cbn [dt]; rewrite <- app_assoc; reflexivity).
  rewrite walk_stkL by apply nz_dt. rewrite tl0_dt. f_equal.
  change (2 :: rev K ++ p :: Dr) with ((2 :: rev K) ++ p :: Dr). rewrite enc_app. reflexivity.
Qed.
Lemma dsc_sw : forall D K,
  match dsc K D with
  | DEnd K' => sweepE (stkL K) (enc D) = End (stkL K')
  | DTurn D' => exists K1 W, sweepE (stkL K) (enc D) = Turn K1 W /\ walk K1 W = Some (enc (2 :: D'))
  | DFail => True
  end.
Proof.
  induction D as [|d D' IH]; intro K; [reflexivity|].
  destruct d as [|[|[|[|e]]]].
  - exact (IH (0 :: K)).
  - exact (IH (1 :: K)).
  -  destruct K as [|[|p] K']; [exact I| |].
    + destruct K' as [|pp K'']; [exact I|]. exact (IH (0 :: 1 :: S pp :: K'')).
    + cbn [dsc Nat.leb Nat.sub]. exists (stkL K'), (repeat Tp p ++ T1 :: enc (0 :: D')). split.
      * cbn [stkL map app enc dt repeat sweepE Nat.add Nat.leb Nat.sub]. rewrite ?Nat.sub_0_r. reflexivity.
      * rewrite Nat.sub_0_r. apply walk_turn. reflexivity.
  -  destruct K as [|[|p] K']; [exact I| |].
    + destruct K' as [|pp K'']; [exact I|]. exact (IH (1 :: 1 :: S pp :: K'')).
    + cbn [dsc Nat.leb Nat.sub]. exists (stkL K'), (repeat Tp p ++ T1 :: enc (1 :: D')). split.
      * cbn [stkL map app enc dt repeat sweepE Nat.add Nat.leb Nat.sub]. rewrite ?Nat.sub_0_r. reflexivity.
      * rewrite Nat.sub_0_r. apply walk_turn. reflexivity.
  -  destruct K as [|[|p] K']; [exact I| |].
    + destruct K' as [|pp K'']; [exact I|]. cbn [dsc Nat.leb Nat.sub]. destruct e as [|e].
      * exists (stkL (S pp :: K'')), (repeat Tp 0 ++ T1 :: enc (0 :: D')). split; [reflexivity|].
        rewrite (walk_turn (S pp :: K'') 0 (enc (0 :: D')) (0 :: D') eq_refl). cbn [rev]. rewrite <- app_assoc. reflexivity.
      * exists (stkL (S pp :: K'')), (repeat Tp 0 ++ T1 :: enc (S e :: D')). split.
        { cbn [stkL map app enc dt repeat sweepE Nat.add Nat.leb Nat.sub Nat.eqb]. rewrite <- ?app_assoc. reflexivity. }
        rewrite (walk_turn (S pp :: K'') 0 (enc (S e :: D')) (S e :: D') eq_refl). cbn [rev]. rewrite <- app_assoc. reflexivity.
    + cbn [dsc Nat.leb Nat.sub]. exists (stkL K'), (repeat Tp p ++ T1 :: enc (S (S e) :: D')). split.
      * cbn [stkL map app enc dt repeat sweepE Nat.add Nat.leb Nat.sub]. rewrite ?Nat.sub_0_r, <- ?app_assoc. reflexivity.
      * rewrite Nat.sub_0_r. apply walk_turn. reflexivity.
Qed.
Theorem dround_sound D D' c T : T = tE \/ T = t1 -> dround D = Some (D', c) ->
  roundT (enc (2 :: D)) T = Some (enc (2 :: D'), T, c).
Proof.
  intros HT H. unfold dround in H. pose proof (dsc_sw D []) as HS.
  change (enc (2 :: D)) with (Tp :: T1 :: enc D). cbv [roundT rest]. change [3] with (stkL []).
  destruct (dsc [] D) as [D1|K|]; [| |discriminate].
  - injection H as <- <-. destruct HS as (K1 & W & -> & ->). reflexivity.
  - rewrite HS. destruct K as [|[|f] K1]; [discriminate| |].
    + destruct K1 as [|b K2]; [discriminate|]. injection H as <- <-.
      assert (HE : endT (stkL (0 :: b :: K2)) T = Some (stkL (S b :: K2), [T1], T, 4)) by (destruct HT as [->| ->]; reflexivity).
      rewrite HE. pose proof (walk_turn (S b :: K2) 0 [] [] eq_refl) as HW. cbn [repeat app] in HW. rewrite HW. reflexivity.
    + injection H as <- <-.
      assert (HE : endT (stkL (S f :: K1)) T = Some (stkL K1, repeat Tp f ++ [T1], T, 2)).
      { destruct HT as [->| ->]; cbn [stkL map app endT Nat.add Nat.leb Nat.sub]; rewrite ?Nat.sub_0_r; reflexivity. }
      rewrite HE. rewrite (walk_turn K1 f [] [] eq_refl). reflexivity.
Qed.
