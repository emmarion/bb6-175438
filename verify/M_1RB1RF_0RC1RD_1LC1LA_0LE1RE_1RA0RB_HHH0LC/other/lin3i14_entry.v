From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e358_entry lin3e476_step lin3e584_plan lin3e684_fund lin3e690_price lin3e756_wide lin3e91_chain lin3e93_sweep lin3e96_ind lin3h84_ice lin3i14_e599_paid lin3i14_e606_gate lin3i14_e756_wide lin3r_rules.
From Coq Require Import Arith Lia ZArith NArith List String.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e584_plan lin3e221_loop lin3e476_step lin3i14_e606_gate lin3e690_price lin3e93_sweep.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque LevelInv altitude p4 lin3e605_dispatch.inRange lin3e686_select.startDepth lin3e694_law.driveReturn.
Local Open Scope nat_scope.
Local Transparent lin3i14_e606_gate.LevelInv.
Definition iceAfter m u gd (src:Q*tape) :=
 lin3i14_e606_gate.LevelInv m true u gd (gd mod 4) src /\
 lin3e684_fund.longReserve m true u /\
 lin3i14_e599_paid.restored m (lin3e476_step.reserve_at true u) src.
Theorem ice_after m u gd (src:Q*tape) :
 3<=m -> 9<=level m -> c0 -[tm]->+ src ->
 src=lin3e96_ind.DthAt (S m) (lin3e91_chain.Fb1R (S m)) false gd (lin3h84_ice.iceFar (S u)) ->
 lin3e358_entry.room_after m gd (3*p4 (u-17))%Z ->
 lin3e584_plan.altitude (level m) (level m-8)+80<=u-17 ->
 iceAfter m u gd src.
Proof.
 intros M K B E Rm A.
 assert (RA:lin3e476_step.reserve_at true u=u-17) by reflexivity.
 pose proof (lin3e684_fund.depth_fits m true u K ltac:(rewrite RA;exact A)) as L.
 pose proof L as (Fit & _ & N & D & _).
 assert (V:lin3i14_e606_gate.LevelInv m true u gd (gd mod 4) src).
 { unfold lin3i14_e606_gate.LevelInv. cbv zeta. rewrite RA in *.
   split;[exact M|]. split;[exact B|]. split;[exact Fit|]. split;[exact Rm|]. split;[exact E|].
   split;[exact N|reflexivity]. }
 split;[exact V|]. split;[exact L|].
 exact (lin3i14_e599_paid.restore_request m _ src (lin3i14_e606_gate.fields_full _ _ _ _ _ _ V) (D 1 ltac:(clear - K;lia))).
Qed.
Lemma room_less m gd (d d':Z) : (d'<=d)%Z -> lin3e358_entry.room_after m gd d -> lin3e358_entry.room_after m gd d'.
Proof. intros L H k K. specialize (H k K). lia. Qed.
Lemma ice_wide m u gd z (src:Q*tape) :
 iceAfter m u gd src -> 0<z -> z+7<=level m -> lin3e690_price.affordable (level m) z true u ->
 (Z.of_nat gd<=p4 (lin3e584_plan.altitude (level m) (S z)-3))%Z ->
 lin3i14_e756_wide.Wide m true u gd (gd mod 4) z lin3e756_wide.Inner src.
Proof.
 intros (V & _) Z0 Z7 Af G. split;[exact V|]. cbn [lin3i14_e756_wide.band].
 exact (conj Z0 (conj Z7 (conj Af G))).
Qed.
