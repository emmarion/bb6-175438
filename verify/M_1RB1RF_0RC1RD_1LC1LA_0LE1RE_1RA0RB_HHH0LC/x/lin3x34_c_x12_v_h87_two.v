From L3 Require lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e40_l3 lin3e39_inst lin3e20_zone lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3e41_fin lin3e302_pure lin3h32_line lin3e522_land.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Open Scope Z_scope.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Open Scope Z_scope.
Local Notation okG := lin3h32_line.okG.
Lemma two_okP ka c v : (9<=ka<=166)%nat -> lin3x17_row.occurs c ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*seed ka) ->
 lin3e40_l3.lo3K ka<=v<=lin3e40_l3.M3K ka -> okG (e2 ka) v.
Proof.
 intros K Q E Band. assert (K7:(7<=ka<=166)%nat) by lia.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (@lin3x17_row.value_any true ka v c ltac:(lia) E Q Band) as [Land Merge].
 split;[exact Band|]. split;[|exact Merge].
 exact (proj2 (lin3e522_land.upper_land_iff (upstairs ka) _ ltac:(unfold upstairs,Pnx;lia)) Land).
Qed.
