From BusyCoq Require BB62 TM.
From L3 Require lin3e668_law lin3e671_law lin3e695_law lin3e787_stop lin3e83_law lin3ex7_c_w12_level lin3ex7_c_w14_dec lin3ex7_c_w14_facts lin3ex7_pow lin3f01_guard lin3f18_sweep lin3f27_link lin3i22_rear lin3v05_end lin3v19_floor lin3v19_hstep lin3v22_step lin3v23_chain lin3v23_low lin3v23_rows lin3x16_rest lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
From L3 Require Import lin3ex7_c_y03_num lin3ex7_c_y03_gap lin3ex7_c_y03_level lin3ex7_c_w48_fast.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation childT := lin3ex7_c_w14_facts.childT.
Local Notation childOutR := lin3v23_chain.childOutR.
Local Notation handOKR := lin3v23_low.handOKR.
Local Notation resOf := lin3v19_floor.resOf.
Theorem child_level_step_two3W n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=lin3e223_place.upperP k in let C:=rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=1000000)%Z ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossTwo -> lin3f01_guard.tailArith k q lin3e787_stop.CrossTwo -> lin3f18_sweep.seedGap k ->
 lin3e695_law.rootFirst k C -> 12<=C -> C+3<=q -> C mod 4=3 ->
 lin3e83_law.pK k=X -> Z.of_nat (finalK k)=F ->
 lin3ex7_c_w12_level.levelT k z X F U2 U3 U4 us=true -> childT k U4 us z=true -> (U2+4<=F)%Z ->
 lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3v19_hstep.childOutH n z (19+4*q) (3*P+7) (2*PK k+4) (resOf n) dst /\ lin3v22_step.handOK n z (19+4*q) (3*P+7) (2*PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Zc Cs Ta Sg First C12 Cq3 M2 EX EF T Ct G Last Start Nx.
 assert (K7:7<=k) by (clear - Ek;lia).
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K7 Ek EX EF T) as (_ & St & S2 & _).
 exact (lin3v23_rows.child_step_two3_tie n0 z src Ek K4 Z1 Zc (lin3ex7_c_w12_level.level_entry k z X F U2 U3 U4 us K7 Ek EX EF T) S2 (or_introl First) Cs Ta Sg
   First C12 M2 Cq3 St (lin3ex7_c_w14_dec.ends_of n z X F U2 U3 U4 us Ek K7 EX EF T G) (lin3ex7_c_w14_dec.child_dec n z X F U2 U3 U4 us Ek K7 EX EF T Ct _ Last) Start Nx).
Qed.
Definition kindT (r:RegLevel) : bool := match gS r,gR r,gW r with Two,First,Paid => true | _,_,_ => false end.
Definition twoT (n0 z:nat) (r:RegLevel) : bool := (Z.of_nat z<=?1000000)%Z &&& let k:=level (S n0) in
 kindT r &&& Nat.eqb (k mod 4) 0 &&& (gC r mod 4=?3)%Z &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&& gapT k (gC r).
Section Two.
Variables (n0 z:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation P := (lin3e223_place.upperP k).
Theorem two_level : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> twoT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\
  childOutR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (19+4*q) (3*P+7) (2*PK k+4) (resOf n) dst /\
  handOKR lin3v23_rows.lowaS lin3v23_rows.lowbS n z (19+4*q) (3*P+7) (2*PK k+4).
Proof.
 intros Start Nx H. unfold twoT in H. apply both in H. destruct H as (Zc & H). apply Z.leb_le in Zc. cbv zeta in H.
 apply both in H. destruct H as (H & Gt).
 do 6 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 apply Nat.eqb_eq in A4. apply Z.leb_le in A1,A2.
 destruct (reg_parts n0 z r A0) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (C12:12<=C) by (clear - Big;lia).
 pose proof (mod_date k r 3 V A3) as Cm. pose proof (gap_ok k (gC r) K Pk V Gt) as Sg.
 unfold kindT in H. unfold rowsP in Rw. destruct (gS r),(gR r),(gW r);try discriminate H.
 cbn [stopP rootP] in SP,RP. cbv zeta in SP,RP.
 destruct (child_level_step_two3W n0 z src _ _ _ _ _ _ Kz A4 Z1 Zc (proj1 SP) (proj2 SP) Sg RP C12 Cq3 Cm EX EF Rw A A1 Fl Start Nx) as (dst & Run & O & Hd).
 exact (ex_intro _ dst (conj Run (conj (lin3x16_rest.out_std _ _ _ _ _ _ _ O) (lin3x16_rest.hand_std _ _ _ _ _ Hd)))).
Qed.
Theorem two_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> twoT n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. destruct (two_level Start Nx H) as (dst & Run & Out & Hand). exists dst. split;[exact Run|]. unfold lin3x32_frame.lineEntry. do 5 eexists. split;[exact Out|exact Hand].
Qed.
End Two.
End WidthS.
