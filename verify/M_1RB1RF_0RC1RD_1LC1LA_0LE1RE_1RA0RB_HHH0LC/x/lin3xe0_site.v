From BusyCoq Require TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e223_token lin3e224_class lin3e308_test lin3e368_origin lin3e36_res lin3e37_lean lin3e700_space lin3e712_rest lin3e787_after lin3e787_pair lin3e787_site lin3e787_stop lin3e83_law lin3e91_chain lin3e92_inv lin3e96_ind lin3f01_enter lin3f01_site lin3f01_trail lin3r_rules lin3v09_head.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e91_chain lin3e712_rest.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps.
From L3 Require Import lin3e787_stop lin3e787_pair.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e37_lean lin3e137_cnt lin3e223_token lin3e223_place lin3e308_test lin3e368_origin lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e787_after lin3e787_site lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair lin3f01_trail lin3f01_enter.
Local Open Scope nat_scope.
Local Transparent pairSite lin3e787_shift.beforeShift.
Local Opaque trainRuns olderRuns trailIndex tailAt headFits.
From L3 Require Import lin3f01_site lin3v09_head.
From L3 Require lin3f12_gap lin3b2_rle lin3e20_den lin3e9_inv lin3e699_pin lin3e699_guard lin3e134_tok lin3e0_fastphi lin3xe0_num.
From L3 Require Import lin3e705_end lin3e92_crossz lin3e224_rear lin3e35_kap lin3e17_val lin3xe0_step lin3xe0_trail.
Import ListNotations.
(* lin3xe0_site: THE SITE LAW OF A CrossTwo STOP IN THE LATE REGIME (twin of lin3f01_site.tail_two / lin3v09_site.tail_four_room).
   lateBand: R = 2^pK / (1021 measured) between 320320/69000 = 4.6423 and 14/3 = 4.6667. *)
Definition lateBand k q : Prop := let y:=lin3e699_pin.measured k q in
 (320320*(1021*y)<=69000*2^pK k /\ 3*2^pK k<=14*(1021*y))%Z.
(* train A without its first marker, then the word gap w and the older rows *)
Definition shortTrain k (w:nat) (O:list lin3b2_rle.run) : list lin3b2_rle.run :=
 lin3e20_den.trainRunsN (dtsN (PK k-1)) ([(S1,12%N);(S0,1%N);(S1,2%N)]++(S0,N.of_nat w)::O).
Definition lateSite n q rear dst :=
 let ka:=level n in let h:=S (18+4*q) in let j:=firstIndex false (18+4*q) in let d:=3+2*(q+2) in
 let a:=trailIndex ka h in let i:=i0K ka+(a-2) in
 exists s m,carryData ka (20+8*q+8) (S (S (3+2*q))) s m /\
 tailLate n (Lres (S n) (Fb1R (S n))) h a (S d)
  (lateObj ka (tokJ ka (i+2) (S d+2)) (L6K ka) (6*lin3e0_fastphi.LpF (PK ka-1))%N
    (shortTrain ka (lowerGap ka j d (bigToken s m)) (trailRuns (previousGaps ka q) rear))) dst /\
 seriesL ka (S d) (tailSeed (S n)+1) (turnsLeft (S n) h) (lateObjs n h a (S d)).

Lemma train_first k w O : 3<=k ->
 lin3b2_rle.den (trainRuns (PK k) w O) 0inf=lin3e9_inv.trailR [(6*lin3e0_fastphi.LpF (PK k-1))%N] (lin3b2_rle.den (shortTrain k w O) 0inf).
Proof.
 intro K. Local Transparent trainRuns. unfold trainRuns,shortTrain. Local Opaque trainRuns.
 assert (E:exists x,PK k=S x) by (exists (PK k-1);unfold PK;lia). destruct E as (x & E). rewrite E.
 replace (S x-1) with x by lia. reflexivity.
Qed.

Theorem tail_two_late n q rear c :
 let ka:=level n in 7<=ka ->
 partialSpace n q -> stopSpec ka (20+8*(q+2)) (3+2*(q+2)) CrossTwo ->
 lateBand ka q -> pairSite n q rear CrossTwo c ->
 exists dst,c -[tm]->* dst /\ lateSite n q rear dst.
Proof.
 intros ka K7 Room Test (Bd1 & Bd2) (A & s & m & C & Bound & After).
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After.
 unfold lateSite. cbv zeta. fold ka.
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. set (j:=firstIndex false k) in *.
 rewrite <-J in Test. cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & Bad).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After.
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 1 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+1) with (S k) in I1,A4,X,Ei,Ea by lia.
 set (a:=trailIndex ka (S k)) in *. set (i:=i0K ka+(a-2)) in *.
 assert (Ej:i=j) by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w:=lowerGap ka j d (bigToken s m)) in *.
 set (l:=Lres (S n) (Fb1R (S n))) in *.
 assert (V1:valOKh ka i (S d+1)).
 { rewrite Ej. replace (S d+1) with (2+d) by lia. apply V. lia. }
 destruct (placed_trail n (S k) (S d) w l O c (pairBase ka false k+10) I1 F
    ltac:(change (a<=pairBase ka false k+10);lia) ltac:(lia) V1 After) as (Pay & Start).
 fold ka a in Pay,Start. rewrite lin3f12_gap.six_gap in Start.
 unfold largeExp in E.
 assert (Ex:expOK i (2+S d)) by (rewrite Ej;unfold expOK;lia).
 assert (Price:(2^pK ka<=1280*Yq ka i (2+S d))%Z).
 { apply (cross_fail ka i (S d) K);[rewrite Ej;apply V;lia|exact Ex|rewrite Ej;exact Bad]. }
 assert (U:Yq ka j (2+d)=lin3e699_pin.measured ka q) by (rewrite J;exact (lin3e699_guard.meter_formula ka (q+2))).
 pose proof (lin3e134_tok.Yq_j1 ka K j (2+d) ltac:(lia) ltac:(unfold lin3e134_tok.expZ;lia)) as B0.
 pose proof (lin3e134_tok.Yq_i2 ka K j (S (2+d)) ltac:(unfold lin3e134_tok.expZ;lia)) as A0.
 pose proof (lin3e134_tok.Yq_i2 ka K j (2+d) ltac:(unfold lin3e134_tok.expZ;lia)) as A1.
 assert (Y2:Yq ka (i+2) (S d+2)=(1021*lin3e699_pin.measured ka q)%Z).
 { rewrite Ej. replace (S d+2) with (S (2+d)) by lia. lia. }
 assert (Mp:(0<lin3e699_pin.measured ka q)%Z).
 { pose proof (Z.pow_pos_nonneg 2 (pK ka) ltac:(lia) ltac:(unfold pK;lia)). lia. }
 assert (Cp:(capK ka<=tokJ ka (i+2) (S d+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y ka K (i+2) (S d+1) ltac:(lia) ltac:(rewrite Ej;unfold lin3e134_tok.expZ;lia))).
   rewrite Ej. replace (S d+1) with (2+d) by lia. lia. }
 destruct (finish_cross_late n l (S k) a (S d) _ (shortTrain ka w O) _ c K7 A4 ltac:(lia) X ltac:(lia) Ex Price Cp
   ltac:(fold ka i;rewrite Y2;exact (conj Bd1 Bd2)) eq_refl (train_first ka w O K) Start) as (dst & Run & End & Ser).
 exists dst. split;[exact Run|]. exists s,m. split;[exact C|exact (conj End Ser)].
Qed.
