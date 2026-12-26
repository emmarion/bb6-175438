From BusyCoq Require Import Individual62.
From L3 Require Import lin3r_rules.
From Coq Require Import List ZArith Lia.
From L3 Require Import lin3e221_loop lin3e35_kap lin3e699_guard lin3y03_num lin3xr8_y03_gap lin3y03_level lin3xr8_y03_level lin3w48_fast lin3xr8_w48_fast.
From L3 Require Import lin3xe4_kid.
From L3 Require lin3exk_levels lin3xu3_back.
Import ListNotations.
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
(* lin3xu3_kid: the CHILD level step over the rear left by the shorter child at the root (lin3exk_root.shortBottom), date C = 1 mod 4, contact band 352 X < 15 A <= 472 X, row two paid, stop One / Three / Four / Full.
   Parts: root_short (the visit), child_bottom (the reading, lin3xu3_back), early_short (the stop pass), the merge stop over any rear (here), child_step_genM (the step). *)
Theorem miss_law_merge n : let k:=level n in let q:=lastTurn k in
 7<=k -> k mod 4=0 -> lin3v04_band.fullBand k q -> lin3xe4_law.siteLawM n lin3e787_stop.MergeTwo.
Proof.
 intros k q K Four Bd B c (Test & Site). fold k q in Test,Site |- *.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 pose proof (lin3v04_band.full_stop _ _ Bd) as Stop. rewrite Stop in Test,Site. cbn [lin3e787_site.selected] in Site.
 destruct (lin3v04_tail.tail_merge_base n q _ c (lin3e700_space.room_to_cross n K) Test (lin3v04_band.full_deficit k K Bd) Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K)) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n K) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
Definition stopF (s:stopKind) : bool := match s with One|Three|Four|Full => true | _ => false end.
Theorem stop_missF n z s : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopF s=true -> stopP k s -> rootDate k mod 2=1 -> lin3xe4_stop.early k -> lin3x05_child.occGap k ->
 exists mode,lin3xe4_law.siteLawM n mode /\ lin3xe4_stop.childStopM n mode (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk So SP Odd Ea Og.
 destruct (lin3xe4_kid.stopN s) eqn:N;[exact (lin3xe4_kid.stop_miss n z s Ek K4 Pk N SP Odd Ea Og)|].
 destruct s;try discriminate So;try discriminate N. assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3w23_marker.last_marker k K Pk) as Lm. pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20.
 pose proof (proj2 (proj1 (lin3ex4_kid.size_ok k Full K))) as Cb. cbn [stopP lin3y03_kid.hhOf lin3y03_kid.cbOf] in *. cbv zeta in SP. pose proof (proj1 SP) as B.
 exists lin3e787_stop.MergeTwo. split;[exact (miss_law_merge n K K4 B)|].
 exact (lin3xe4_stop.stop_of_exitM n _ _ _ K Cb Lm Odd Ea Og (lin3x04_exits.merge_exit n K K4 B U20) U20).
Qed.
(* the level step, premises on numbers only *)
Theorem child_short n0 z (s:stopKind) (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=rootDate k in
 let v:=lin3e729_caller.returnFields (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (lin3e653_start.horizonX k) in
 let hh:=hhOf s q in let cb:=cbOf s (PK k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z -> (64<=pK k)%Z -> 12<=C -> C+4<=q ->
 C mod 4=1 -> lin3exk_law.shorted k ->
 stopF s=true -> stopP k s -> lin3x05_child.occGap k ->
 lin3e785_join.entryPrices k z lin3e756_wide.Inner -> lin3e786_test.secondOK k=true -> lin3e786_switch.secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (lin3f27_link.botFront FE v) ->
 c0 -[tm]->+ src -> nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  lin3v23_chain.childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (6*P+18) cb (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z hh (6*P+18) cb.
Proof.
 intros n k q P C v hh cb Ek K4 Z1 Zc Pk C12 Cq M Sh So SP Og EP S2 St SE Dec Start Nx.
 assert (K:7<=k) by lia.
 assert (O:C mod 2=1).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). symmetry. apply (Nat.mod_unique _ 2 (2*(C/4)));lia. }
 destruct (stop_missF n z s Ek K4 Pk So SP O (lin3xu3_back.early_short k K O Sh) Og) as (mode & Law & Stop).
 destruct (lin3ex4_kid.size_ok k s K) as (C0 & Hh).
 exact (lin3xe4_head.child_step_genM (lin3exk_root.shortBottom k) n0 z mode hh cb (6*P+18) src Ek K4 Z1 Zc C0 Hh EP S2 O
   (fun U c A=>lin3exk_root.root_short n U c K O Sh A) (le_n _) (lin3xu3_back.child_bottom k K M Sh)
   Law Stop C12 Cq St SE Dec Start Nx).
Qed.
(* the thinnest table branch, for an isolated level: number width a parameter (lin3xr8), the root band by lin3exk_levels.shortT.  The root field gR of the table is NOT read. *)
Section WidthS.
Context {wdt:lin3xr8_width.Width}.
Definition headS (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 stopF (gS r) &&& lin3xe4_kid.isPaid (gW r) &&& (gC r mod 4=?1)%Z &&& Nat.eqb (k mod 4) 0 &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& (64<=?scaleT k)%Z &&&
 sizeT k z r &&& stopT k (gS r) (gQ r) &&& childT k (row 2 r) (above z r) z &&& ogapT k (gC r).
Theorem short_line (n0 z:nat) (r:RegLevel) (src:Q*tape) : let k:=level (S n0) in
 headS n0 z r=true -> lin3exk_levels.shortT k (gC r)=true -> rowsT k z r=true ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof.
 intros k H Ro Rw Start Nx. set (n:=S n0) in *. unfold headS in H. cbv zeta in H. fold n in H. fold k in H.
 do 10 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 (* H stop, A8 paid, A7 mod, A6 route, A5 C+4, A4 row, A3 scale, A2 size, A1 stopT, A0 childT, A ogap *)
 apply Z.eqb_eq in A7. apply Nat.eqb_eq in A6. apply Z.leb_le in A5,A4,A3. rewrite <-(scale_ok k) in A3.
 assert (Ew:gW r=Paid) by (destruct (gW r);try discriminate A8;reflexivity).
 unfold sizeT in A2. do 7 (apply both in A2;let B:=fresh "B" in destruct A2 as (A2 & B)). apply Nat.eqb_eq in A2. apply Nat.leb_le in B5. apply Z.leb_le in B1,B2,B3,B4.
 assert (K:7<=k) by (clear - A2;lia).
 destruct (stop_ok k (gS r) (gQ r) K A1) as (VQ & SP).
 destruct (lin3exk_levels.short_level k (gC r) K ltac:(clear - B3;lia) ltac:(rewrite Zeven_mod;clear - A7;pose proof (Z.div_mod (gC r) 4 ltac:(discriminate)) as D;rewrite A7 in D;rewrite D;replace (4*(gC r/4)+1)%Z with (1+(2*(gC r/4))*2)%Z by ring;rewrite Z_mod_plus_full;reflexivity) Ro) as (V & Sh).
 pose proof (final_ok k (gC r) ltac:(clear - B3;lia) V) as EF. pose proof (scale_ok k) as EX.
 unfold rowsT in Rw. cbv zeta in Rw. apply both in Rw. destruct Rw as (Fr & Rw). pose proof (front_ok _ _ _ Fr) as Fl. rewrite Ew in Rw. rewrite level_eq in Rw.
 assert (M:rootDate k mod 4=1) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,V;exact A7).
 destruct (lin3xr8_w48_c_w12_level.row2 k z _ _ _ _ _ _ K A2 EX EF Rw) as (V2 & St & S2 & _).
 pose proof (lin3xr8_w48_c_w12_level.level_entry k z _ _ _ _ _ _ K A2 EX EF Rw) as EP.
 pose proof (fun fr=>lin3xr8_w48_c_w14_dec.child_dec n z _ _ _ _ _ _ A2 K EX EF Rw A0 fr Fl) as Dec.
 pose proof (lin3xr8_w48_c_w14_dec.ends_of n z _ _ _ _ _ _ A2 K EX EF Rw A4) as SE.
 pose proof (ogap_ok k (gC r) K A3 V A) as Og.
 assert (C12:12<=rootDate k) by (clear - B3 V;lia). assert (Cq:rootDate k+4<=lastTurn k) by (clear - V VQ A5;lia).
 destruct (child_short n0 z (gS r) src A2 A6 B5 ltac:(clear - B4;lia) A3 C12 Cq M Sh H SP Og EP S2 St SE (Dec _) Start Nx) as (d & R & O & Hd).
 exists d. split;[exact R|]. unfold lin3x32_frame.lineEntry. do 5 eexists. split;[exact O|exact Hd].
Qed.
End WidthS.
