From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e671_law.
From L3 Require lin3e786_fields lin3xe3_num lin3xe3_root lin3xe3_line lin3xe4_site lin3xe4_miss lin3xe4_child lin3xe4_head lin3xe4_kid lin3xe4_stop lin3x05_child lin3x05_guard lin3exi_root lin3exi_bottom lin3f10_guard lin3b2_rle
 lin3e699_guard lin3e668_law lin3e437_six lin3e554_source lin3e653_start lin3e729_caller lin3e785_join lin3e756_wide lin3e786_test lin3e786_switch lin3w07_pair lin3v23_rows lin3v23_head lin3v23_chain lin3v23_low lin3v19_floor lin3f27_link
 lin3i22_rear lin3e690_price lin3ex4_kid lin3e93_sweep lin3y03_kid lin3y03_num lin3e83_law lin3e35_kap lin3e257_measured lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate upperP lin3x05_guard.contact lin3xe3_root.lean2Bottom lin3exi_root.leanBottom.
(* lin3exi_step (exploration).
     root_any   : ONE statement holding the band of level 148 (LEAN2, C = 3 mod 4) and the lean band (any odd C).  It is a union of two laws with two different rears,
                  not a derivation of one from the other: 148 is NOT an instance of root_leanU (its contact lies below 26/3).
     root_148   : level 148's root step read off root_any
     child_lean : the whole CHILD level step over a lean root, C = 3 mod 4, reading band 8.67 .. 10.66, for the stops One / Three / Four; premises on numbers only *)
Definition anyBand k : Prop := (rootDate k mod 4=3 /\ lin3xe3_root.lean2Band k) \/ (rootDate k mod 2=1 /\ lin3exi_root.roomy k).
Definition anyBottom k U : list lin3b2_rle.run :=
 if (0<?lin3xe3_num.overrun (upperP k) (lin3x05_guard.contact k))%Z then lin3xe3_root.lean2Bottom k U else lin3exi_root.leanBottom k U.
Lemma lean2_over k : 7<=k -> lin3xe3_root.lean2Band k -> (0<lin3xe3_num.overrun (upperP k) (lin3x05_guard.contact k))%Z.
Proof.
 intros K (Lo & Hi). pose proof (lin3xe3_root.big_up k K) as B. destruct (lin3exi_bottom.size_facts _ B) as (w & E & _ & Wp & T1 & T2 & S0).
 rewrite <-lin3e93_sweep.p4_eq in Lo,Hi. unfold lin3xe3_num.overrun. rewrite S0. lia.
Qed.
Theorem root_any n U c : let k:=level n in 7<=k -> anyBand k -> lin3e786_fields.atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (anyBottom k U) dst.
Proof.
 intros k K [(M & B)|(O & R)] A;unfold anyBottom.
 - rewrite (proj2 (Z.ltb_lt _ _) (lean2_over k K B)). exact (lin3xe3_root.root_lean2 n U c K M B A).
 - rewrite (proj2 (Z.ltb_ge _ _) (proj2 R)). exact (lin3exi_root.root_leanU n U c K O R A).
Qed.
Theorem root_148 n U c : level n=148 -> rootDate 148 mod 4=3 -> lin3xe3_root.lean2Band 148 -> lin3e786_fields.atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (lin3xe3_root.lean2Bottom 148 U) dst.
Proof.
 intros E M B A. pose proof (root_any n U c) as R. cbv zeta in R. rewrite E in R. specialize (R ltac:(lia) (or_introl (conj M B)) A).
 unfold anyBottom in R. rewrite (proj2 (Z.ltb_lt _ _) (lean2_over 148 ltac:(lia) B)) in R. exact R.
Qed.
Lemma early_lean k : 7<=k -> rootDate k mod 2=1 -> lin3exi_root.roomy k -> lin3xe4_stop.early k.
Proof.
 intros K O (R1 & R2). pose proof (lin3exi_root.room_over _ _ (lin3xe3_root.big_up k K) R2) as R3.
 destruct (lin3xe3_root.half_facts k (rootDate k) K O) as (E & _).
 exact (proj2 (lin3xe3_root.early_bounds k (rootDate k) K O (conj R3 R1) (rootDate k/2) ltac:(rewrite E;lia))).
Qed.
Theorem root_law n : let k:=level n in 7<=k -> rootDate k mod 2=1 -> lin3exi_root.roomy k -> lin3xe4_child.rootLaw (lin3exi_root.leanBottom k) n.
Proof. intros k K M B U c A. exact (lin3exi_root.root_leanU n U c K M B A). Qed.
Theorem bottom_law k : 7<=k -> rootDate k mod 4=3 -> lin3exi_bottom.leanBand k -> lin3xe4_head.bottomLaw (lin3exi_root.leanBottom k) k (6*upperP k+18).
Proof.
 intros K M B U y e Y Lim F. exact (lin3exi_bottom.bottom_three k U 19 y e K M B ltac:(unfold lin3f10_guard.rOK;lia) Y Lim F).
Qed.
Theorem child_lean n0 z (s:lin3y03_num.stopKind) (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lin3e699_guard.lastTurn k in let P:=upperP k in let C:=rootDate k in
 let v:=lin3e729_caller.returnFields (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (lin3e653_start.horizonX k) in
 let hh:=lin3y03_kid.hhOf s q in let cb:=lin3y03_kid.cbOf s (lin3e35_kap.PK k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z -> (64<=lin3e83_law.pK k)%Z -> 12<=C -> C+4<=q ->
 C mod 4=3 -> lin3exi_bottom.leanBand k ->
 lin3xe4_kid.stopN s=true -> lin3y03_num.stopP k s -> lin3x05_child.occGap k ->
 lin3e785_join.entryPrices k z lin3e756_wide.Inner -> lin3e786_test.secondOK k=true -> lin3e786_switch.secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (lin3f27_link.botFront lin3f27_link.FE v) ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (6*P+18) cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (6*P+18) cb.
Proof.
 intros n k q P C v hh cb Ek K4 Z1 Zc Pk C12 Cq M B So SP Og EP S2 St SE Dec Start Nx.
 assert (K:7<=k) by lia.
 assert (O:C mod 2=1).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). symmetry. apply (Nat.mod_unique _ 2 (2*(C/4)+1));lia. }
 pose proof (lin3exi_bottom.band_roomy k K B) as R.
 destruct (lin3xe4_kid.stop_miss n z s Ek K4 Pk So SP O (early_lean k K O R) Og) as (mode & Law & Stop).
 destruct (lin3ex4_kid.size_ok k s K) as (C0 & Hh).
 exact (lin3xe4_head.child_step_genM (lin3exi_root.leanBottom k) n0 z mode hh cb (6*P+18) src Ek K4 Z1 Zc C0 Hh EP S2 O (root_law n K O R) (le_n _) (bottom_law k K M B)
   Law Stop C12 Cq St SE Dec Start Nx).
Qed.
