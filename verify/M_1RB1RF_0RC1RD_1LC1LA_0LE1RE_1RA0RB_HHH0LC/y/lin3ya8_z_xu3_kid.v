(* lin3ya8_z_xu3_kid: lin3xu3_kid over the base of lin3ya0: NO LEVEL CAP.  Written by work/lin3ya8/gen.py: only the items that depend on them and that the base lacks; the rest is imported. *)
From BusyCoq Require Import Individual62.
From L3 Require lin3e223_place lin3e437_six lin3e554_source lin3e573_order lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e83_law lin3ex4_kid lin3exk_law lin3exk_root lin3f27_link lin3i22_rear lin3v05_end lin3v19_floor lin3v23_head lin3v23_low lin3v23_rows lin3w07_pair lin3w23_marker lin3w48_c_w14_facts lin3x04_stop lin3x05_child lin3xe4_law lin3xe4_stop lin3xs6_z_v23_chain lin3xs6_z_x04_exits lin3xs6_z_xe4_head lin3xs6_z_xe4_stop lin3y03_kid.
From L3 Require Import lin3r_rules.
From Coq Require Import List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e35_kap lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe4_kid lin3ya0_z_xe4_kid.
From L3 Require lin3xu3_back lin3ya8_z_xu3_back.
Import ListNotations.
From L3 Require Import lin3xu3_kid.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lastTurn lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e223_place.upperP.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation upperP := lin3e223_place.upperP.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation FE := lin3f27_link.FE.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation childT := lin3w48_c_w14_facts.childT.
Theorem stop_missF n z s : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopF s=true -> stopP k s -> rootDate k mod 2=1 -> lin3xe4_stop.early k -> lin3x05_child.occGap k ->
 exists mode,lin3xe4_law.siteLawM n mode /\ lin3xs6_z_xe4_stop.childStopM n mode (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk So SP Odd Ea Og.
 destruct (lin3xe4_kid.stopN s) eqn:N;[exact (lin3ya0_z_xe4_kid.stop_miss n z s Ek K4 Pk N SP Odd Ea Og)|].
 destruct s;try discriminate So;try discriminate N. assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3w23_marker.last_marker k K Pk) as Lm. pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20.
 pose proof (proj2 (proj1 (lin3ex4_kid.size_ok k Full K))) as Cb. cbn [stopP lin3y03_kid.hhOf lin3y03_kid.cbOf] in *. cbv zeta in SP. pose proof (proj1 SP) as B.
 exists lin3e787_stop.MergeTwo. split;[exact (miss_law_merge n K K4 B)|].
 exact (lin3xs6_z_xe4_stop.stop_of_exitM n _ _ _ K Cb Lm Odd Ea Og (lin3xs6_z_x04_exits.merge_exit n K K4 B U20) U20).
Qed.
Theorem child_short n0 z (s:stopKind) (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=rootDate k in
 let v:=lin3e729_caller.returnFields (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (lin3e653_start.horizonX k) in
 let hh:=hhOf s q in let cb:=cbOf s (PK k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z -> (64<=pK k)%Z -> 12<=C -> C+4<=q ->
 C mod 4=1 -> lin3exk_law.shorted k ->
 stopF s=true -> stopP k s -> lin3x05_child.occGap k ->
 lin3e785_join.entryPrices k z lin3e756_wide.Inner -> lin3e786_test.secondOK k=true -> lin3e786_switch.secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (lin3f27_link.botFront FE v) ->
 c0 -[tm]->+ src -> nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (6*P+18) cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (6*P+18) cb.
Proof.
 intros n k q P C v hh cb Ek K4 Z1 Zc Pk C12 Cq M Sh So SP Og EP S2 St SE Dec Start Nx.
 assert (K:7<=k) by lia.
 assert (O:C mod 2=1).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). symmetry. apply (Nat.mod_unique _ 2 (2*(C/4)));lia. }
 destruct (stop_missF n z s Ek K4 Pk So SP O (lin3xu3_back.early_short k K O Sh) Og) as (mode & Law & Stop).
 destruct (lin3ex4_kid.size_ok k s K) as (C0 & Hh).
 exact (lin3xs6_z_xe4_head.child_step_genM (lin3exk_root.shortBottom k) n0 z mode hh cb (6*P+18) src Ek K4 Z1 Zc C0 Hh EP S2 O
   (fun U c A=>lin3exk_root.root_short n U c K O Sh A) (le_n _) (lin3ya8_z_xu3_back.child_bottom k K M Sh)
   Law Stop C12 Cq St SE Dec Start Nx).
Qed.
