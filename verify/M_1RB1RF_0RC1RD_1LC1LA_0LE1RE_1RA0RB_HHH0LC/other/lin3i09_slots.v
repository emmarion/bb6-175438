From L3 Require lin3e20_zone lin3e223_place lin3e257_budget lin3e257_forget lin3e257_gate lin3e257_measured lin3e259_index lin3e27_geo lin3e288_reserve lin3e35_kap lin3e38_k2 lin3e41_tow lin3e42_fast lin3e504_hist lin3e548_cut lin3e549_second lin3e551_gap lin3e668_law lin3e720_land lin3e722_price lin3e724_origin lin3e724_save lin3e724_tok lin3e735_fee lin3f27_link lin3h99_word.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e41_tow lin3e223_place lin3e257_measured lin3e504_hist.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e27_geo lin3e259_index lin3e548_cut.
Local Open Scope nat_scope.
Local Opaque lam2.
From L3 Require Import lin3e720_land lin3e722_price lin3e724_origin lin3e724_tok lin3e724_save lin3e735_fee lin3e551_gap lin3e668_law lin3e257_forget lin3e257_gate lin3e257_budget lin3e42_fast lin3e548_cut lin3e288_reserve lin3e504_hist lin3e549_second lin3e259_index.
Local Open Scope nat_scope.
Lemma word_guard (P n:nat) (G:N) (a b:Z) :
 RegA P -> P mod 4=0 -> earlyPrice P a -> earlyPrice P b -> richToken P (Z.of_N G) ->
 lin3h99_word.botGuardW P lin3f27_link.FE (n,middleFee P b,None,Some (save P G a b)).
Proof.
 intros R D A B Zr. unfold lin3h99_word.botGuardW.
 pose proof (saved_price P a b (Z.of_N G) R D A B Zr) as S0. cbv zeta in S0.
 rewrite N2Z.id in S0.
 split;[reflexivity|]. split;[exact D|].
 split;[exact (middle_price P b R D B)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 R))|exact (proj2 S0)].
Qed.
Lemma two_next d r r' (n:nat) (G:N) :
 localNext d r' (localNext d r (n,G,None,None))=
 (S n,middleFee (dP d) (outR d r' (S n)),None,Some (save (dP d) G (outR d r n) (outR d r' (S n)))).
Proof. reflexivity. Qed.
Lemma slots_two k C : 12<=C -> C mod 4=2 ->
 let u:=S (finalCall C) in let v:=launch u in let d:=lowD k 3 in let n:=markerAt 2 v in
 slots k C=(S n,middleFee (upperP k) (outR d (scaleR d (lin3e504_hist.due k v)) (S n)),None,
   Some (save (upperP k) (Z.to_N (normalGap k u)) (outR d (lin3e504_hist.due k v) n)
     (outR d (scaleR d (lin3e504_hist.due k v)) (S n)))).
Proof.
 intros L M u v d n. unfold slots. cbv zeta. rewrite (tail_phase C L),M. fold u v d n.
 change (atR d 2 (lin3e504_hist.due k v,(n,Z.to_N (normalGap k u),None,None)))
  with (moveR d (moveR d (lin3e504_hist.due k v,(n,Z.to_N (normalGap k u),None,None)))).
 unfold moveR. cbn [fst snd]. exact (two_next d _ _ n _).
Qed.
Theorem root_slots_two k C :
 7<=k -> firstOver k C -> 12<=C -> C mod 4=2 ->
 lin3h99_word.botGuardW (upperP k) lin3f27_link.FE (slots k C).
Proof.
 intros K F L M. rewrite (slots_two k C L M). cbv zeta.
 set (u:=S (finalCall C)). set (v:=launch u).
 assert (V:v+2=C /\ 4*u+7<C).
 { unfold v,u,launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 assert (M1:S (markerAt 2 v)=markerAt 2 (S v)).
 { unfold markerAt,v,launch. rewrite !Nat.sub_diag,!Nat.add_0_l.
   pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
   pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(lia)). lia. }
 apply word_guard.
 - exact (regA_PL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - exact (earlier k C v K F ltac:(unfold v,launch;lia) ltac:(lia)).
 - change (scaleR (lowD k 3) (lin3e504_hist.due k v)) with (lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(due_step k v ltac:(lia)),M1.
   exact (earlier k C (S v) K F ltac:(lia) ltac:(lia)).
 - pose proof (return_price k C u K F (proj2 V)) as Rt.
   assert (N0:(0<=normalGap k u)%Z).
   { destruct Rt as ((A & _) & _). pose proof (lin3f27_link.p4_nonneg (Pnx (upperP k))). lia. }
   rewrite Z2N.id by exact N0. exact Rt.
Qed.
