From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3s_frame.
From Coq Require Import List Arith Lia Bool.
Import ListNotations.
Lemma arrive l0 n W s K R : psweep [3] W = Some (2 :: s :: K) ->
  cfgr l0 n (Tp :: T1 :: W) R -[tm]->+ (ls (base l0 (3 + n)) K <* [1]^^s) <* <[0;1;1;0] {{B}}> R.
Proof.
  intro H. pose proof (round_reach_end W _ l0 n R H) as H1. unfold CBr in H1. cbn [ls rs lpow app Str_app] in H1 |- *.
  exact H1.
Qed.
