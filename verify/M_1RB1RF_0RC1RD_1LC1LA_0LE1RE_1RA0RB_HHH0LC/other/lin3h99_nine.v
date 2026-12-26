From L3 Require lin3e223_place lin3e257_gate lin3e257_measured lin3e288_reserve lin3e42_fast lin3e512_turn lin3e722_price lin3e724_save lin3e724_tok lin3e735_fee lin3f27_link lin3h15_e504_hist lin3h15_e505_step lin3h99_word.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e223_place lin3e512_turn lin3h15_e504_hist.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e42_fast lin3h15_e505_step.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Lemma word_guard (P n:nat) (G:N) (a b:Z) :
 lin3e42_fast.RegA P -> P mod 4=0 -> lin3e722_price.earlyPrice P a -> lin3e722_price.earlyPrice P b ->
 lin3e724_tok.richToken P (Z.of_N G) ->
 lin3h99_word.botGuardW P lin3f27_link.FE (n,lin3e735_fee.middleFee P b,None,Some (lin3e288_reserve.save P G a b)).
Proof.
 intros R D A B Zr. unfold lin3h99_word.botGuardW.
 pose proof (lin3e724_save.saved_price P a b (Z.of_N G) R D A B Zr) as S0. cbv zeta in S0.
 rewrite N2Z.id in S0.
 split;[reflexivity|]. split;[exact D|].
 split;[exact (lin3e735_fee.middle_price P b R D B)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 R))|exact (proj2 S0)].
Qed.
Lemma two_adv ka (Q1 Q2 d:nat) (G:N) :
 @advance true ka Q2 (@advance true ka Q1 (startRow d G))=
 (S d,lin3e735_fee.middleFee (upperP ka) (lin3e257_gate.outR (lin3e257_measured.lowD ka 3) (@due true ka Q2) (S d)),None,
  Some (lin3e288_reserve.save (upperP ka) G (lin3e257_gate.outR (lin3e257_measured.lowD ka 3) (@due true ka Q1) d)
    (lin3e257_gate.outR (lin3e257_measured.lowD ka 3) (@due true ka Q2) (S d)))).
Proof. reflexivity. Qed.
