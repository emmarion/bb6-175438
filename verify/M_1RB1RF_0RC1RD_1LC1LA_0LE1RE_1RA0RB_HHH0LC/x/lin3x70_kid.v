From BusyCoq Require BB62 TM.
From L3 Require lin3e257_measured lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e690_price lin3e695_law lin3e696_law lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e83_law lin3f01_guard lin3f01_site lin3f03_guard lin3f18_sweep lin3f27_link lin3i22_rear lin3v05_end lin3v19_floor lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3w07_pair lin3w23_marker lin3w32_cstop lin3w48_c_w12_level lin3w48_c_w14_dec lin3w48_c_w14_facts lin3x04_site lin3x04_step lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_gap lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3v23_chain.childOutR.
Local Notation handOKR := lin3v23_low.handOKR.
Local Notation resOf := lin3v19_floor.resOf.
Local Notation CrossThree := lin3e787_stop.CrossThree.
Theorem child_step_three_low n0 z (src:Q*tape) :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=lin3e223_place.upperP k in let C:=rootDate k in
 let d:=lin3e437_six.secondD k in let r2:=lin3e554_source.initialUpper k in let m:=lin3e668_law.finalCall C in
 let v:=lin3e729_caller.returnFields d r2 (lin3e653_start.horizonX k) in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z ->
 lin3e785_join.entryPrices k z lin3e756_wide.Inner -> lin3e786_test.secondOK k=true -> lin3e696_law.rootCase k C ->
 lin3e787_stop.chooseStop k q=CrossThree -> lin3f01_guard.tailArith k q CrossThree ->
 0<lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) q -> lin3f18_sweep.seedGap k ->
 lin3e695_law.rootFirst k C -> 12<=C -> C+3<=q ->
 (C mod 4=0 \/ C mod 4=1 /\ 0<lin3e659_bound.wideMarker d r2 m) -> lin3e786_switch.secondToll k=true ->
 lin3w07_pair.secondEnds0 n -> lin3v23_rows.childDec4 n z (lin3f27_link.botFront lin3f27_link.FE v) ->
 c0 -[tm]->+ src -> nextAt n0 z false (fun t u=>lin3e690_price.affordable k z t u) src ->
 exists dst,src -[tm]->+ dst /\
  childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (3*P+9) (3*PK k+8) (resOf n) dst /\
  handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (3*P+9) (3*PK k+8).
Proof.
 intros n k q P C d r2 m v Ek K4 Z1 Zc EP S2 RC Cs Ta Lm Sg Rfi C12 Cq3 Ph St SE Dec Start Nx.
 assert (K7:7<=k) by (clear - Ek;lia). pose proof (lin3x04_step.pk_big k K7) as PKb.
 assert (C0:33<=3*PK k+8<=4*PK k+9) by (clear - PKb;lia).
 assert (Hh:8*q+36<=2*(20+4*q)<=8*q+42) by (clear;lia).
 assert (Tg:lin3f01_site.tailGuard n q CrossThree).
 { pose proof (lin3f03_guard.last_four n K7) as G. cbv zeta in G. fold k q in G. rewrite Cs in G.
   exact (G (lin3f03_guard.arith_four k q CrossThree Ta)). }
 exact (lin3x04_step.child_step_genZL n0 z CrossThree (20+4*q) (3*PK k+8) src Ek K4 Z1 Zc C0 Hh EP S2 RC
   (lin3x04_site.site_law_guard n CrossThree K7 K4 Cs Tg)
   (lin3w32_cstop.child_stop_three n z Ek K4 Cs Ta Lm RC Sg) Rfi C12 Cq3 Ph St SE Dec Start Nx).
Qed.
Theorem child_level_step_three0 n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=lin3e223_place.upperP k in let C:=rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z ->
 lin3e787_stop.chooseStop k q=CrossThree -> lin3f01_guard.tailArith k q CrossThree -> lin3f18_sweep.seedGap k -> (64<=lin3e83_law.pK k)%Z ->
 lin3e695_law.rootFirst k C -> 12<=C -> C+3<=q -> C mod 4=0 ->
 lin3e83_law.pK k=X -> Z.of_nat (finalK k)=F ->
 lin3w48_c_w12_level.levelT k z X F U2 U3 U4 us=true -> childT k U4 us z=true -> (U2+4<=F)%Z ->
 lin3w48_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (3*P+9) (3*PK k+8) (resOf n) dst /\
  handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (3*P+9) (3*PK k+8).
Proof.
 intros n k q P C Ek K4 Z1 Zc Cs Ta Sg Pk First C12 Cq3 M0 EX EF T Ct G Last Start Nx.
 assert (K7:7<=k) by (clear - Ek;lia).
 destruct (lin3w48_c_w12_level.row2 k z X F U2 U3 U4 us K7 Ek EX EF T) as (_ & St & S2 & _).
 exact (child_step_three_low n0 z src Ek K4 Z1 Zc (lin3w48_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T) S2 (or_introl First) Cs Ta (lin3w23_marker.last_marker k K7 Pk) Sg
   First C12 Cq3 (or_introl M0) St (lin3w48_c_w14_dec.ends_of n z X F U2 U3 U4 us Ek K7 EX EF T G) (lin3w48_c_w14_dec.child_dec n z X F U2 U3 U4 us Ek K7 EX EF T Ct _ Last) Start Nx).
Qed.
Definition kindT (r:RegLevel) : bool := match gS r,gR r,gW r with Three,First,Paid => true | _,_,_ => false end.
Definition zeroT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 kindT r &&& Nat.eqb (k mod 4) 0 &&& (gC r mod 4=?0)%Z &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&& gapT k (gC r).
Section Zero.
Variables (n0 z:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation P := (lin3e223_place.upperP k).
Theorem zero_level : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> zeroT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\
  childOutR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (3*P+9) (3*PK k+8) (resOf n) dst /\
  handOKR lin3v23_rows.lowaS lin3v23_head.lowbZ n z (20+4*q) (3*P+9) (3*PK k+8).
Proof.
 intros Start Nx H. unfold zeroT in H. cbv zeta in H.
 apply both in H. destruct H as (H & Gt).
 do 6 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 apply Nat.eqb_eq in A4. apply Z.leb_le in A1,A2.
 destruct (reg_parts n0 z r A0) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 pose proof (mod_date k r 0 V A3) as Cm. pose proof (gap_ok k (gC r) K Pk V Gt) as Sg.
 unfold kindT in H. unfold rowsP in Rw. destruct (gS r),(gR r),(gW r);try discriminate H.
 cbn [stopP rootP] in SP,RP. cbv zeta in SP,RP.
 exact (child_level_step_three0 n0 z src _ _ _ _ _ _ Kz A4 Z1 Zc (proj1 SP) (proj2 SP) Sg Pk RP C12 Cq3 Cm EX EF Rw A A1 Fl Start Nx).
Qed.
Theorem zero_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> zeroT n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. destruct (zero_level Start Nx H) as (dst & Run & Out & Hand). exists dst. split;[exact Run|]. unfold lin3x32_frame.lineEntry. do 5 eexists. split;[exact Out|exact Hand].
Qed.
End Zero.
