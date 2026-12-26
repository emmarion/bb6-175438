From L3 Require lin3e20_zone lin3e233_mark lin3e233_train lin3e242_limit lin3e271_full lin3e288_reserve lin3e514_deficit lin3e525_tick lin3h22_values lin3h24_nine.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e233_mark lin3e233_train lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e242_limit lin3e288_reserve lin3e525_tick lin3h24_nine.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Lemma exit_sizes (e C:nat) : e+3<=C ->
 let E:=e+S C+3 in let E2:=finalSize (PEof C) (E-1) in let p:=S (E-1+PEof C) in
 2*C+6<=p /\ p+4<=4*C+9 /\ lin3e233_mark.scales3 (S (4*C+8)) (E2-2) /\ E2=S (S (E2-2)) /\
 3+lin3e233_train.z3 (S (4*C+8)) (E2-2)=e+7*C+21 /\ E<=E2 /\ E2<=e+7*C+21.
Proof. intros H E E2 p. unfold lin3e233_mark.scales3,lin3e233_train.z3,p,E2,finalSize,PEof,E. lia. Qed.
Lemma two_state ka (tok:nat) :
 ([@lin3h22_values.amountAt true ka 3;(4*@lin3h22_values.amountAt true ka 3-3*@lin3h22_values.amountAt true ka 2)%Z],
  lin3e525_tick.sixGap (lin3e514_deficit.upstairs ka),
  Some (lin3e271_full.train_cost (lin3e514_deficit.upstairs ka) (4*@lin3h22_values.amountAt true ka 2-3*@lin3h22_values.amountAt true ka 1)%Z
     (4*@lin3h22_values.amountAt true ka 3-3*@lin3h22_values.amountAt true ka 2)%Z),
  Some (lin3e288_reserve.save (lin3e514_deficit.upstairs ka) (N.of_nat (tok-2)) (@lin3h22_values.amountAt true ka 1)
     (4*@lin3h22_values.amountAt true ka 2-3*@lin3h22_values.amountAt true ka 1)%Z))=rowTwoState ka tok.
Proof. reflexivity. Qed.
