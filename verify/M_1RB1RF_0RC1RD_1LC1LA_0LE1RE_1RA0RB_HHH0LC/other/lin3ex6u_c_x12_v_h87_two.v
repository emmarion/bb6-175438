From L3 Require lin3e304_many lin3e627_cost lin3h68_price lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e40_l3 lin3e39_inst lin3e20_zone lin3e514_deficit lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3h32_line lin3e522_land.
Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h36_four.
Local Open Scope Z_scope.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation e3 := (e4 (level 5) 0).
Local Notation rich := lin3e288_reserve.rich.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Open Scope Z_scope.
Local Notation BL ka := (lin3h68_price.basePriceL true ka).
Local Notation WS ka := (lam3*BL ka).
Local Notation xs ka := (fun u:nat=>am ka (S u)).
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Notation firstLoss := lin3e627_cost.firstLoss.
Local Notation landsUntil := lin3e627_cost.landsUntil.
Local Notation massG := lin3h32_line.massG.
Local Notation okG := lin3h32_line.okG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation ladderG := lin3h32_line.ladderG.
Lemma two_okP ka c v : (9<=ka<=ka)%nat -> lin3x17_row.occurs c ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*seed ka) ->
 lin3e40_l3.lo3K ka<=v<=lin3e40_l3.M3K ka -> okG (e2 ka) v.
Proof.
 intros K Q E Band. assert (K7:(7<=ka<=ka)%nat) by lia.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (@lin3x17_row.value_any true ka v c ltac:(lia) E Q Band) as [Land Merge].
 split;[exact Band|]. split;[|exact Merge].
 exact (proj2 (lin3e522_land.upper_land_iff (upstairs ka) _ ltac:(unfold upstairs,Pnx;lia)) Land).
Qed.
