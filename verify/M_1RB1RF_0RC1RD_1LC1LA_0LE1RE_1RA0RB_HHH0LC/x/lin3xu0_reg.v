(* lin3xu0_reg (stage lin3xu0, ROWGEN): THE ROWS PART OVER THE EXISTING TABLE lin3xs4_reg.ProdLevel, one test (lin3xu0_kind.rowsK) for all rows, row two included.  NO new table type.
   Stops and roots are lin3xs4_reg's tests, used, not copied.  genLevelT n0 z t : num, stop, root, genRows.  Rows left out are ties.
   gen_step : the test -> the step of one level.   Refused: a row four and up unpaid at an even date (no arrival law); Carry in adjacent rows; Carry in row two under an occupied root; an occupied root at C = 3 mod 4 with row two unpaid. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3e20_zone lin3e223_place lin3e257_budget lin3e257_measured lin3e41_tow lin3e504_hist lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex4_pass lin3ex4_root lin3f27_link lin3i22_rear lin3i42_link lin3i48_level lin3r_rules lin3v05_end lin3w11_rows lin3w12_rowg lin3w23_marker lin3w41_band lin3w43_face lin3w48_c_w12_level lin3w48_c_w18_low lin3w48_c_w18_pinch lin3w48_c_w24_two lin3w48_c_w43_level lin3w48_fast lin3w54_wfast lin3x05_case lin3x05_cross lin3x05_guard lin3x05_pass lin3x05_shape lin3x05_site lin3xd7_root lin3xd9_reg lin3xe0_reg lin3xe2_num lin3xe2_reg lin3xe2_rows lin3xe6_odd lin3xf5_kid lin3xg0_reg lin3xg0_rest lin3xh1_reg lin3xh1_root lin3xi2_face lin3xi2_num lin3xi9_reg lin3xm8_reg lin3xo5_root lin3xp0_reg lin3xp1_reg lin3xp1_stop lin3xp7_gone lin3xs4_more lin3xs4_parts lin3xs4_product lin3xs4_roots lin3xs4_rows lin3xs4_stop lin3xs4_tails lin3y03_gap lin3y04_switch.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast.
From L3 Require Import lin3xe2_num.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation F1 := lin3f27_link.F1.
Lemma mod_nat k C a : Z.of_nat (rootDate k)=C -> (C mod 4=?Z.of_nat a)%Z=true -> rootDate k mod 4=a.
Proof. intros V H. apply Z.eqb_eq in H. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,V. exact H. Qed.

From L3 Require lin3e38_lvl lin3w48_c_w12_level lin3xu0_cap lin3xs4_reg lin3xu0_row lin3xu0_state lin3xu0_level lin3xu0_arr lin3xu0_arrive lin3exv_dates lin3exv_edge lin3xt3_two.
From L3 Require lin3xe2_reg lin3xe2_num.
From L3 Require Import lin3xs4_reg lin3xu0_state lin3xu0_kind.
Local Notation rkind := lin3xe2_num.rkind.
Local Notation arrT := lin3xu0_arr.arrT.
Local Notation okPaid := lin3xu0_arr.okPaid.
Local Notation quiet := lin3xu0_arrive.quiet.
Local Notation FE := lin3f27_link.FE.
Local Notation isF1 := lin3w48_c_w12_level.isF1.
(* row two's kinds in the rows' kinds *)
Definition kindTwo (kd:secKind) : lin3xe2_num.rkind := match kd with SPaid | STight => lin3xe2_num.Norm | SOdd => lin3xe2_num.OddU | SEven | SZero => lin3xe2_num.EvenU end.
Definition rowsAll (t:ProdLevel) : list (Z*rkind) := (fst (pTwo t),kindTwo (snd (pTwo t)))::pRows t.
Definition headIs (p:rstate->bool) (rows:list (Z*rstate)) : bool := match rows with (_,s)::_ => p s | nil => false end.
Definition genRows (k z:nat) (X F:Z) (b:bool) (p:rstate->bool) (rows:list (Z*rkind)) : bool :=
 let us:=lin3xe2_reg.fill (3+z) (F+1)%Z rows in let tb:=table k X (3+z) in let vs:=statesK (F+1)%Z us in
 headIs p vs &&& rowsK k X (getE k X tb) 0 b (F+1)%Z us &&& arrT X (getE k X tb 1) vs &&& isF1 (List.last (rowsFr FE vs) FE).
Definition anyS (s:rstate) : bool := true.
Definition noCarry (s:rstate) : bool := negb (isCarry s).
Definition genParts (k z:nat) (one:bool) (t:ProdLevel) : bool := let X:=scaleT k in let C:=pC t in let F:=((C-12)/4)%Z in
 if plainR (pR t) then rootT k (pR t) C &&& genRows k z X F false anyS (rowsAll t) else
 if (C mod 4=?1)%Z then genRows k z X F false noCarry (rowsAll t) &&&
   (if rootT k (pR t) C then (match pR t with Low | High => true | _ => false end) else one &&& (match pR t with High => true | _ => false end) &&& lin3xh1_reg.rootW k C)
 else (C mod 4=?3)%Z &&& (match pR t with Low | Mid | High => true | _ => false end) &&& rootT k (pR t) C &&& genRows k z X F true okPaid (rowsAll t).
Definition numG (k z:nat) (t:ProdLevel) : bool :=
 Nat.eqb k (z+7) &&& Nat.leb 2 z &&& (Z.of_nat z+16<=?1000000)%Z &&& (2*(8*Z.of_nat k+64)<=?pC t)%Z &&& (pC t+3<=?pQ t)%Z &&& (Z.of_nat k<=?1000000)%Z.
Definition genLevelT (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in numG k z t &&&
 let one:=oneStop n0 (pS t) (pQ t) in (if one then true else twoStop n0 (pS t) (pQ t)) &&& genParts k z one t.
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation upperP := lin3e223_place.upperP.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation RootLaw := lin3xs4_parts.RootLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation RootOK := lin3xs4_product.RootOK.
Local Notation SecondLaw := lin3xs4_parts.SecondLaw.
Local Notation SecondOK := lin3xs4_parts.SecondOK.
Local Notation TailLaw := lin3xs4_parts.TailLaw.
Local Notation RestOK := lin3xs4_parts.RestOK.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation mark k := (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k))).
Local Notation RowsOK := lin3xs4_product.RowsOK.
Local Notation EntryOK := lin3xs4_product.EntryOK.
Lemma last_any {A} (l:list A) : forall a f g,List.last (a::l) f=List.last (a::l) g.
Proof. induction l as [|b l IH];intros a f g;[reflexivity|]. exact (IH b f g). Qed.
Section Gen.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Local Notation X := (scaleT k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 2<=z.
Hypothesis Zb : (Z.of_nat z+16<=1073741824)%Z.
Hypothesis Kb : (Z.of_nat k<=1000000)%Z.
Lemma g7 : 7<=k. Proof. clear - Kz. lia. Qed.
Lemma low_of us e3 : arrT X e3 us=true -> lin3xu0_level.lowCarry us=true.
Proof.
 unfold lin3xu0_arr.arrT,lin3xu0_level.lowCarry. destruct us as [|[U2 s2] [|[U3 s3] us]];[discriminate|discriminate|]. intro H. apply both in H. destruct H as (H & _). cbn [List.skipn].
 rewrite List.forallb_forall in H|-*. intros p Hp. specialize (H p Hp). destruct (snd p);try discriminate H;reflexivity.
Qed.
Lemma front_free us f f' : headIs (fun s=>match s with Tie => false | _ => true end) us=true -> rowsFr f us=rowsFr f' us.
Proof. destruct us as [|[U st] us];[discriminate|]. cbn [headIs rowsFr]. intro H. destruct st;try discriminate H;reflexivity. Qed.
Lemma flats_head p vs : p Tall=p Paid -> headIs p (flats vs)=headIs p vs.
Proof. intro E. destruct vs as [|[U st] vs];[reflexivity|]. cbn [flats List.map fst snd headIs]. destruct st;try reflexivity. symmetry. exact E. Qed.
Theorem rows_part F b p rows : Z.of_nat (finalK k)=F -> p Tall=p Paid -> (b=true -> raisedOK k 0) -> genRows k z X F b p rows=true ->
 exists us,length us=3+z /\ headIs p us=true /\ Facts k 0 us /\ arrT X (lin3w48_fast.direct k X 1) us=true /\ forall f,(b=true -> f<>lin3f27_link.FV) -> RowsOK n0 z f (rowsV k 0 b us).
Proof.
 intros EF Ep Rs H. pose proof g7 as K. pose proof (scale_ok k) as EX. unfold genRows in H. cbv zeta in H. rewrite get_eq in H. apply both in H. destruct H as (H & Fr). apply both in H. destruct H as (H & Ar). apply both in H. destruct H as (Hp & Rw).
 destruct (rowsK_states _ _ _ _ _ _ _ Rw) as (us & Rs' & Ef). rewrite <-Ef in Hp,Ar,Fr. rewrite (flats_head p us Ep) in Hp. rewrite flats_arr in Ar. rewrite flats_front in Fr.
 assert (Ln:length us=3+z) by (rewrite <-flats_len,Ef,states_len,lin3xe2_reg.fill_len;reflexivity). clear Rw. rename Rs' into Rw.
 assert (EM:Z.of_nat (lin3xu0_row.rM k 0)=(F+1)%Z) by (change (lin3xu0_row.rM k 0) with (S (finalK k));lia).
 destruct (rows_sound k X _ K Kb EX (fun j=>get_eq k X (3+z) j) us 0 b (F+1)%Z FE ltac:(lia) EM Rs ltac:(discriminate) Rw) as (Fs & _).
 exists us. split;[exact Ln|]. split;[exact Hp|]. split;[exact Fs|]. split;[exact Ar|]. intros f Nf.
 assert (Hd:headIs (fun s=>match s with Tie => false | _ => true end) us=true).
 { clear - Ar. destruct us as [|[U2 s2] [|[U3 s3] us]];[discriminate Ar|discriminate Ar|]. unfold lin3xu0_arr.arrT in Ar. apply both in Ar. destruct Ar as (_ & Ar). destruct s2;try reflexivity. discriminate Ar. }
 refine (lin3xu0_level.rows_ok n0 z Kz Z2 X (F+1)%Z _ b us f Kb EX (fun j=>get_eq k X (3+z) j) EM Rs Nf Ln (low_of us _ Ar) Rw _).
 rewrite (front_free us f FE Hd). destruct us as [|q us0];[discriminate Hd|]. destruct q as [U2 s2]. cbn [rowsFr] in Fr|-*.
 rewrite (last_any _ _ f FE). destruct (List.last _ FE);try discriminate Fr;reflexivity.
Qed.
Theorem arrival_part b us : Facts k 0 us -> length us=3+z -> arrT X (lin3w48_fast.direct k X 1) us=true ->
 exists U2 s2 tl,us=(U2,s2)::tl /\
 (s2=Carry -> b=false -> forall R,RootLawB n0 R -> EntryOK n0 z R (rowsV k 0 b us)) /\
 (s2<>Carry -> SecondLaw n0 C (rowV k 0 false s2) /\ (12<=C -> C mod 4=3 -> okPaid s2=true -> SecondLaw n0 (S C) (rowV k 0 true s2)) /\
   TailLaw n0 z (rowsV k 1 false tl) /\ rowsV k 0 b us=rowV k 0 b s2::rowsV k 1 false tl).
Proof.
 intros F Ln A. destruct us as [|[U2 s2] [|[U3 s3] us]];[discriminate A|discriminate A|]. exists U2,s2,((U3,s3)::us). split;[reflexivity|].
 unfold lin3xu0_arr.arrT in A. apply both in A. destruct A as (Q & A). cbn [length] in Ln. pose proof g7 as K. pose proof (scale_ok k) as EX.
 split.
 - intros -> -> R Rl. exact (lin3xu0_arr.entry_zero n0 z Kz ltac:(clear - Z2;lia) Zb R U2 U3 s3 us ltac:(lia) A Q F Rl).
 - intro N2. assert (N1:s2<>Tie) by (intros ->;discriminate A). pose proof F as F0. cbn [Facts] in F. destruct F as (F2 & _ & _ & F).
   split;[exact (lin3xu0_arr.head_law n0 z Kz ltac:(clear - Z2;lia) s2 N1 N2 F2)|]. split;[intros L M O;exact (lin3xu0_arr.head_occ n0 z Kz ltac:(clear - Z2;lia) s2 L M O F2)|].
   split;[|destruct s2;try reflexivity;exfalso;exact (N2 eq_refl)].
   assert (Ds:s3=Carry \/ s3<>Carry) by (destruct s3;[right;discriminate|right;discriminate|right;discriminate|right;discriminate|right;discriminate|left;reflexivity]).
   destruct Ds as [->|N3];[|exact (lin3xu0_arr.tail_quiet n0 z Kz U3 s3 us ltac:(lia) N3 Q F)].
   assert (A':lin3xu0_cap.cap4E (lin3w48_fast.direct k X 1) U3 (U3/2)%Z X=true /\ match us with (_,s4)::_ => okPaid s4 | nil => false end=true) by (destruct s2;try (exfalso;apply N1;reflexivity);try (exfalso;apply N2;reflexivity);exact (both _ _ A)).
   destruct A' as (C4 & A4). destruct us as [|[U4 s4] us];[discriminate A4|]. cbn [List.forallb] in Q. apply andb_prop in Q. destruct Q as (_ & Q).
   refine (lin3xu0_arr.tail_carry n0 z Kz ltac:(clear - Z2;lia) U3 U4 s4 us ltac:(cbn [length] in Ln;lia) A4 Q _ F). unfold lin3xu0_arrive.cap4.
   rewrite lin3xu0_cap.cap4_e in C4. destruct F as (_ & V3 & _). change (lin3xu0_row.rU k 1) with (lin3e653_start.horizonY k) in *.
   pose proof (lin3xu0_cap.cap4_ok k 1 _ _ _ (lin3e653_start.horizonY k/2) U3 (U3/2)%Z X K (lin3xu0_row.row_is k 1 K ltac:(lia)) EX V3 ltac:(rewrite Nat2Z.inj_div,V3;reflexivity) ltac:(apply Nat.Div0.div_le_upper_bound;lia) C4) as Q4.
   match goal with |- (?a<=4*?b)%Z => assert (Q5:(2*a<=8*b)%Z) by exact Q4;clear - Q5;lia end.
Qed.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis Big : 2*(8*k+64)<=C.
(* an occupied root at C = 3 mod 4 leaves row two's added marker saved or gone *)
Theorem occ_raises r Cz : (match r with Low | Mid | High => true | _ => false end)=true -> rootT k r Cz=true -> C mod 4=3 -> lin3e786_switch.secondToll k=true -> raisedOK k 0.
Proof.
 intros Pl Ro M Tl. pose proof g7 as K. destruct (root_ok k r Cz K Ro) as (_ & _ & RP).
 pose proof (lin3w23_marker.last_marker k K P64) as Mq.
 assert (O:lin3x05_cross.occRoot k).
 { destruct r;try discriminate Pl;cbn [rootP] in RP;cbv zeta in RP.
   - exact (lin3x05_shape.occ_root_low n z Kz M RP Tl Mq). - exact (lin3x05_shape.occ_root_middle n z Kz M RP Tl Mq). - exact (lin3xo5_root.occ_root_high n z Kz M RP Tl Mq). }
 destruct O as (Cs & X4 & _). pose proof (lin3xu0_row.row_is k 0 K ltac:(lia)) as R.
 pose proof (lin3exv_dates.extra_root k _ _ K R M ltac:(clear - Big;lia)) as Lk. unfold raisedOK. cbv zeta. change (lin3xu0_row.rM k 0) with (S (finalK k)).
 refine (lin3exv_edge.extra_total k 0 _ _ _ _ K R _ Lk _).
 - unfold lin3e668_law.finalCall. assert (1<=(C-12)/4) by (apply Nat.div_le_lower_bound;clear - Big;lia). lia.
 - change (lin3e38_lvl.PL k 1) with (upperP k). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia) ltac:(lia)). lia.
Qed.
End Gen.
Theorem gen_step n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> genLevelT n0 z t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold genLevelT,numG in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Pt). apply both in Pt. destruct Pt as (St & Pt). do 5 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 apply Nat.eqb_eq in H. rename H into Kz. apply Nat.leb_le in A3. apply Z.leb_le in A,A0,A1,A2. rename A3 into Z2. assert (Z1:1<=z) by (clear - Z2;lia).
 assert (K:7<=k) by (clear - Kz;lia). unfold genParts in Pt. cbv zeta in Pt.
 assert (Dt:exists r,rootT k r (pC t)=true \/ lin3xh1_reg.rootW k (pC t)=true).
 { destruct (plainR (pR t));[apply both in Pt;destruct Pt as (Pt & _);exists (pR t);left;exact Pt|].
   destruct (pC t mod 4=?1)%Z.
   - apply both in Pt. destruct Pt as (_ & Pt). destruct (rootT k (pR t) (pC t)) eqn:Rt;[exists (pR t);left;exact Rt|apply both in Pt;destruct Pt as (_ & Pt);exists High;right;exact Pt].
   - apply both in Pt. destruct Pt as (Pt & _). apply both in Pt. destruct Pt as (_ & Pt). exists (pR t). left. exact Pt. }
 assert (VP:Z.of_nat (rootDate k)=pC t /\ (64<=lin3e83_law.pK k)%Z).
 { destruct Dt as (r & [D|D]);[destruct (root_ok k r _ K D) as (V & P & _)|destruct (lin3xh1_reg.rootW_ok k _ K D) as (V & P & _)];exact (conj V P). }
 clear Dt. destruct VP as (V & P64). assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A1;lia).
 pose proof (final_ok k (pC t) ltac:(clear - A1;lia) V) as EF.
 (* the stop *)
 assert (Sp:exists mm,StopOK (S n0) z mm /\ lin3xs4_parts.Vis n0 mm /\ (oneStop n0 (pS t) (pQ t)=true -> mm=S (lastTurn k))).
 { destruct (oneStop n0 (pS t) (pQ t)) eqn:O.
   - destruct (one_stop n0 z Kz Z1 P64 _ _ O) as (VQ & Sk). exists (S (lastTurn k)). split;[apply Sk;[fold k in VQ;fold k;clear - V VQ A0;lia|exact Big]|]. split;[left;reflexivity|reflexivity].
   - destruct (two_stop n0 z Kz Z1 P64 _ _ St) as (VQ & Sk). destruct (Sk ltac:(fold k in VQ;fold k;clear - V VQ A0;lia)) as (Sk1 & Pos).
     exists (S (S (lastTurn k))). split;[exact Sk1|]. split;[right;exact (conj eq_refl Pos)|discriminate]. }
 destruct Sp as (mm & Sk & Vi & Vo).
 pose proof (cap_ok z A2) as Zb.
 pose proof (lin3xs4_product.product_level n0 z mm) as PL0.
 destruct (plainR (pR t)) eqn:Pl.
 { apply both in Pt. destruct Pt as (Ro & Rw). destruct (rows_part n0 z Kz Z2 A _ false anyS _ EF eq_refl ltac:(discriminate) Rw) as (us & Ln & _ & Fs & Ar & Ok).
   destruct (plain_root n0 z Kz P64 Big _ _ Pl Ro) as (R & La & Lb & Rk).
   destruct (arrival_part n0 z Kz Z2 Zb false _ Fs Ln Ar) as (U2 & s2 & tl & Eu & AC & AN).
   refine (PL0 R _ Kz Sk (Rk mm Vi) _ (Ok _ ltac:(discriminate)) src Start Nx).
   assert (Ds:s2=Carry \/ s2<>Carry) by (destruct s2;[right;discriminate|right;discriminate|right;discriminate|right;discriminate|right;discriminate|left;reflexivity]).
   destruct Ds as [E|N];[exact (AC E eq_refl R Lb)|]. destruct (AN N) as (S2 & _ & T2 & E). rewrite E.
   exact (lin3xs4_parts.entry_compose n0 z Kz Z1 Zb R _ _ _ La S2 T2). }
 destruct (pC t mod 4=?1)%Z eqn:M1.
 { pose proof (mod_nat k (pC t) 1 V M1) as M. apply both in Pt. destruct Pt as (Rw & Ro). destruct (rows_part n0 z Kz Z2 A _ false noCarry _ EF eq_refl ltac:(discriminate) Rw) as (us & Ln & Hd & Fs & Ar & Ok).
   destruct (arrival_part n0 z Kz Z2 Zb false _ Fs Ln Ar) as (U2 & s2 & tl & Eu & _ & AN).
   assert (N:s2<>Carry) by (rewrite Eu in Hd;intro E2;rewrite E2 in Hd;discriminate Hd).
   destruct (AN N) as (S2 & _ & T2 & E). pose proof (lin3xs4_rows.second_law_one n0 _ (c12 n0 Big) ltac:(fold k;rewrite M;discriminate) S2) as S3.
   assert (Rx:exists R,RootLaw n0 (S (rootDate k)) R /\ RootOK n0 mm R).
   { destruct (rootT k (pR t) (pC t)) eqn:Rt.
     - destruct (occ_one_root n0 z Kz Z1 P64 Big _ _ Ro Rt M) as (R & La & _ & Rk). exists R. exact (conj La (Rk mm Vi)).
     - apply both in Ro. destruct Ro as (Ro & Rw'). apply both in Ro. destruct Ro as (On & _). rewrite (Vo On).
       destruct (occ_wide_root n0 z Kz Z1 P64 Big _ Rw' M) as (R & La & _ & Rk). exists R. exact (conj La Rk). }
   destruct Rx as (R & La & Rk). refine (PL0 R _ Kz Sk Rk _ (Ok _ ltac:(discriminate)) src Start Nx). rewrite E.
   exact (lin3xs4_parts.entry_compose n0 z Kz Z1 Zb R _ _ _ La S3 T2). }
 do 3 (apply both in Pt;let A:=fresh "B" in destruct Pt as (Pt & A)).
 pose proof (mod_nat k (pC t) 3 V Pt) as M.
 (* row two is paid: read off its test, before anything about the raised deadline *)
 assert (Tl:lin3e786_switch.secondToll k=true).
 { pose proof B as B'. unfold genRows in B'. cbv zeta in B'. apply both in B'. destruct B' as (B' & _). apply both in B'. destruct B' as (B' & _). apply both in B'. destruct B' as (Hp & B').
   destruct (rowsK_states _ _ _ _ _ _ _ B') as (vs & Rv & Ef). rewrite <-Ef,(flats_head okPaid vs eq_refl) in Hp. destruct vs as [|[U0 s0] vs];[discriminate Hp|]. cbn [headIs] in Hp.
   cbn [rowsS] in Rv. apply both in Rv. destruct Rv as (Rv & _). rewrite get_eq in Rv. unfold rowS in Rv. apply both in Rv. destruct Rv as (_ & Rv).
   assert (Sd:Sound k 0 U0 false s0) by (apply (row_sound k 0 (scaleT k) U0 ((pC t-12)/4+1)%Z false K ltac:(clear - Kz;lia) A (scale_ok k) ltac:(change (lin3xu0_row.rM k 0) with (S (finalK k));clear - EF;lia) ltac:(discriminate));unfold rowS;exact Rv).
   destruct Sd as (Fa & _). apply (fun H=>proj2 (lin3xu0_arr.head_paid n0 H)). destruct s0;try discriminate Hp;exact Fa. }
 pose proof (occ_raises n0 z Kz Z2 P64 Big _ _ B1 B0 M Tl) as Ra.
 destruct (rows_part n0 z Kz Z2 A _ true okPaid _ EF eq_refl (fun _=>Ra) B) as (us & Ln & Hd & Fs & Ar & Ok).
 destruct (arrival_part n0 z Kz Z2 Zb true _ Fs Ln Ar) as (U2 & s2 & tl & Eu & _ & AN).
 assert (Op:okPaid s2=true) by (rewrite Eu in Hd;exact Hd).
 assert (N:s2<>Carry) by (intros ->;discriminate Op). destruct (AN N) as (_ & S2 & T2 & E). specialize (S2 (c12 n0 Big) M Op).
 destruct (occ_three_root n0 z Kz Z1 P64 Big _ _ B1 B0 M Tl) as (R & La & Ef & Rk).
 refine (PL0 R _ Kz Sk (Rk mm Vi) _ (Ok (lin3xs4_product.rF R) ltac:(rewrite Ef;discriminate)) src Start Nx). rewrite E.
 exact (lin3xs4_parts.entry_compose n0 z Kz Z1 Zb R _ _ _ La S2 T2).
Qed.
