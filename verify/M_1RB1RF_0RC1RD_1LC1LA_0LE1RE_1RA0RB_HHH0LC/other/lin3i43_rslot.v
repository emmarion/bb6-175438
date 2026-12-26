From L3 Require lin3e20_zone lin3e223_place lin3e257_gate lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e42_fast lin3e512_turn lin3e722_price lin3f27_link lin3h15_e504_hist lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate lin3h99_nine lin3h99_price lin3i42_link.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e42_fast lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation FE := lin3f27_link.FE.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Section RootSlot.
Variables k m : nat.
Hypothesis K : 7<=k.
Local Notation DL := (2*m+4).
Hypothesis Lim : forall Q, Q<=2*DL+5 -> RLt k Q.
Local Notation rfd D := (@lin3h17_e512_turn.refund true k D).
Local Notation rootRow := (@advance true k (2*DL+5) (@advance true k (2*(DL+2)) (startRow (DL+2) (rfd DL)))).
Local Notation d0 := (lin3e257_measured.lowD k 3).
Local Notation P0 := (upperP k).
Lemma reg_rootG : lin3e42_fast.RegA P0.
Proof. exact (lin3e42_fast.regA_PL k 1 ltac:(clear - K;lia)). Qed.
Lemma four_rootG : P0 mod 4=0.
Proof. assert (E:P0=(PK k+2)*4) by (unfold upperP,Pnx;clear;lia). rewrite E. apply Nat.Div0.mod_mul. Qed.
Lemma early_at (v j:nat) : 2<=v -> v<=2*DL+5 -> j=lin3e259_index.markerAt 2 v ->
 lin3e722_price.earlyPrice P0 (lin3e257_gate.outR d0 (@due true k v) j).
Proof. intros L U ->. exact (lin3h99_price.early_gen k v K L (Lim v U)). Qed.
Theorem root_slotG : lin3i42_link.botOKG (dP d0) (FE,3) rootRow.
Proof.
 destruct (lin3h99_price.tops DL) as (T1 & T2 & T3 & T4 & T5).
 pose proof (lin3h99_price.refund_gen k DL reg_rootG four_rootG
   (early_at (2*DL+1) (S DL) ltac:(clear;lia) ltac:(clear;lia) T1)
   (early_at (2*DL+2) (S DL) ltac:(clear;lia) ltac:(clear;lia) T2)
   (early_at (2*DL+3) (S (S DL)) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (lin3h99_nine.word_guard P0 (S (DL+2)) (rfd DL) _ _ reg_rootG four_rootG
   (early_at (2*(DL+2)) (DL+2) ltac:(clear;lia) ltac:(clear;lia) T4)
   (early_at (2*DL+5) (S (DL+2)) ltac:(clear;lia) ltac:(clear;lia) T5) Zr) as G.
 rewrite (lin3h99_nine.two_adv k (2*(DL+2)) (2*DL+5) (DL+2) (rfd DL)).
 destruct G as (_ & G). exact (conj eq_refl G).
Qed.
End RootSlot.
