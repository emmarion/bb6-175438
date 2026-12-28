(* 5 former files, each a module of its old name. *)
From L3 Require lin3i22_rear.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_f84_kind c6_to_z09_h2 d0_to_e18_cycle e107_to_e472_return e111_conv_to_int e112_to_e216_room e122_to_i44_rear
 e137_to_e293_walk e206_to_e618_low e22_to_e57_ev e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e318_to_i23_rows e450_to_xw2_fold e494_to_h10_route
 e50_to_e87_run e52_to_e52_e2 e556_to_i44_tape e623_to_w03_size e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen e93_to_e191_boundary f10_to_f10_stage.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v06_coarse.
Import lin3e221_loop lin3e699_guard lin3e671_law lin3e83_law lin3e35_kap lin3e137_cnt.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque rootDate lastTurn.
Local Transparent pK.
Lemma level_system6 n z :
 level n=z+6 ->
 let k:=level n in let p:=Z.of_nat (P0K k) in let F:=Z.of_nat (4^(4+z)) in
 let C:=Z.of_nat (rootDate k) in let q:=Z.of_nat (lastTurn k) in let c:=Z.of_nat (cntA (S n) false) in
 let zz:=Z.of_nat z in
 (3*p+11=368*F /\ 256*(zz+1)<=F /\
  73983*(C-2)+2000*(2*(zz+6)+158)<=2000*p /\ 2000*p<=73984*(C+1)+2000*(2*(zz+6)+171) /\
  35991*(q+1)+1000*(2*(zz+6)+129)<1000*p /\ 1000*p<=35992*(q+2)+1000*(2*(zz+6)+132) /\
  184*F<=6*c+3*(zz+3)+22 /\ 6*c+3*(zz+3)+19<=184*F)%Z.
Proof.
 intro K. cbv zeta.
 pose proof (lin3v06_dates.root_hi (level n) ltac:(lia)) as RH. pose proof (lin3v06_dates.root_lo (level n) ltac:(lia)) as RL.
 pose proof (lin3v06_dates.turn_hi (level n) ltac:(lia)) as TH. pose proof (lin3v06_dates.turn_lo (level n) ltac:(lia)) as TL.
 pose proof (lin3v05_band.p0_pow (level n) ltac:(lia)) as PP.
 pose proof (lin3v06_dates.pow4_lin (level n) ltac:(lia)) as PL4. pose proof (lin3v06_dates.pow4_base (level n) ltac:(lia)) as PB4.
 destruct (lin3v05_front.cnt_closed (S n)) as [C1 C2].
 assert (EN:S n+2=S (4+z)) by (unfold level in K;lia).
 rewrite EN,Nat.pow_succ_r' in C1,C2.
 pose proof (Nat2Z.inj_pow 4 (level n)) as EP. change (Z.of_nat 4) with 4%Z in EP. rewrite <-EP in PL4,PB4. clear EP.
 assert (E4:4^level n=16*4^(4+z)).
 { rewrite K. replace (z+6) with (2+(4+z)) by lia. rewrite Nat.pow_add_r. reflexivity. }
 rewrite E4 in PP,PL4,PB4. unfold pK in RH,RL,TH,TL.
 assert (EK:Z.of_nat (level n)=(Z.of_nat z+6)%Z) by lia.
 assert (EM:Z.of_nat (S n)=(Z.of_nat z+3)%Z) by (unfold level in K;lia).
 revert RH RL TH TL PP PL4 PB4 C1 C2 EM EK.
 generalize (P0K (level n)),(4^(4+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),(S n),(level n).
 intros p F C q c m k RH RL TH TL PP PL4 PB4 C1 C2 EM EK.
 split;[clear -PP;lia|]. split;[clear -PL4 PB4 EK;lia|]. split;[clear -RH EK;lia|]. split;[clear -RL EK;lia|]. split;[clear -TH EK;lia|]. split;[clear -TL EK;lia|].
 split;[clear -C1 C2 EM;lia|clear -C1 C2 EM;lia].
Qed.
Lemma level_system n z :
 level n=z+7 ->
 let k:=level n in let p:=Z.of_nat (P0K k) in let F:=Z.of_nat (4^(5+z)) in
 let C:=Z.of_nat (rootDate k) in let q:=Z.of_nat (lastTurn k) in let c:=Z.of_nat (cntA (S n) false) in
 let zz:=Z.of_nat z in
 (3*p+11=368*F /\ 1024*(zz+1)<=F /\
  73983*(C-2)+2000*(2*(zz+7)+158)<=2000*p /\ 2000*p<=73984*(C+1)+2000*(2*(zz+7)+171) /\
  35991*(q+1)+1000*(2*(zz+7)+129)<1000*p /\ 1000*p<=35992*(q+2)+1000*(2*(zz+7)+132) /\
  184*F<=6*c+3*(zz+4)+22 /\ 6*c+3*(zz+4)+19<=184*F)%Z.
Proof.
 intro K. cbv zeta. assert (K7:7<=level n) by lia.
 pose proof (lin3v06_dates.root_hi (level n) (PeanoNat.Nat.lt_le_incl _ _ K7)) as RH. pose proof (lin3v06_dates.root_lo (level n) (PeanoNat.Nat.lt_le_incl _ _ K7)) as RL.
 pose proof (lin3v06_dates.turn_hi (level n) (PeanoNat.Nat.lt_le_incl _ _ K7)) as TH. pose proof (lin3v06_dates.turn_lo (level n) (PeanoNat.Nat.lt_le_incl _ _ K7)) as TL.
 pose proof (lin3v05_band.p0_pow (level n) ltac:(lia)) as PP.
 pose proof (lin3v06_dates.pow4_lin (level n) (PeanoNat.Nat.lt_le_incl _ _ K7)) as PL4.
 destruct (lin3v05_front.cnt_closed (S n)) as [C1 C2].
 assert (EN:S n+2=S (5+z)) by (unfold level in K;lia).
 rewrite EN,Nat.pow_succ_r' in C1,C2.
 pose proof (Nat2Z.inj_pow 4 (level n)) as EP. change (Z.of_nat 4) with 4%Z in EP. rewrite <-EP in PL4. clear EP.
 assert (E4:4^level n=16*4^(5+z)).
 { rewrite K. replace (z+7) with (2+(5+z)) by lia. rewrite Nat.pow_add_r. reflexivity. }
 rewrite E4 in PP,PL4. unfold pK in RH,RL,TH,TL.
 assert (EK:Z.of_nat (level n)=(Z.of_nat z+7)%Z) by lia.
 assert (EM:Z.of_nat (S n)=(Z.of_nat z+4)%Z) by (unfold level in K;lia).
 revert RH RL TH TL PP PL4 C1 C2 EM EK.
 generalize (P0K (level n)),(4^(5+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),(S n),(level n).
 intros p F C q c m k. intros. lia.
Qed.
Theorem coarse_root n z : level n=z+7 -> lin3v05_step.rootBand n z.
Proof.
 intro K. pose proof (level_system n z K) as S. cbv zeta in S.
 unfold lin3v05_step.rootBand. cbv zeta. rewrite K at 2.
 revert S. generalize (P0K (level n)),(4^(5+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false).
 intros p F C q c S. lia.
Qed.
Theorem coarse_turn6 n z :
 level n=z+6 ->
 let k:=level n in
 2*4^(4+z)+8*lastTurn k+60<=cntA (S n) false /\ rootDate k<=lastTurn k /\
 2*(18+4*lastTurn k)+12<=cntA (S n) false.
Proof.
 intro K. pose proof (level_system6 n z K) as S. cbv zeta in S. cbv zeta.
 revert S. generalize (P0K (level n)),(4^(4+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false).
 intros p F C q c S. lia.
Qed.
Theorem coarse_turn n z :
 level n=z+7 ->
 let k:=level n in
 2*4^(5+z)+8*lastTurn k+60<=cntA (S n) false /\ rootDate k<=lastTurn k /\
 2*(18+4*lastTurn k)+12<=cntA (S n) false.
Proof.
 intro K. pose proof (level_system n z K) as S. cbv zeta in S. cbv zeta.
 revert S. generalize (P0K (level n)),(4^(5+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false).
 intros p F C q c S. lia.
Qed.
Theorem dates_digits6 n z :
 level n=z+6 ->
 let k:=level n in let F:=4^(4+z) in
 1000*lastTurn k<=3412*F.
Proof.
 intro K. pose proof (level_system6 n z K) as S. cbv zeta in S. cbv zeta.
 revert S. generalize (P0K (level n)),(4^(4+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false).
 intros p F C q c S. lia.
Qed.
Theorem dates_digits n z :
 level n=z+7 ->
 let k:=level n in let F:=4^(5+z) in
 331*F<=100*rootDate k /\ 100*rootDate k<=332*F /\ 340*F<=100*lastTurn k /\ 1000*lastTurn k<=3412*F.
Proof.
 intro K. pose proof (level_system n z K) as S. cbv zeta in S. cbv zeta.
 revert S. generalize (P0K (level n)),(4^(5+z)),(rootDate (level n)),(lastTurn (level n)),(cntA (S n) false).
 intros p F C q c S. lia.
Qed.
End lin3v06_coarse.

Module lin3w10_size.
Import lin3e35_kap lin3e137_cnt.
Lemma cntO_bounds m : 46*4^(m+2)<=6*cntA m true+3*m+28 /\ 6*cntA m true+3*m+19<=46*4^(m+2).
Proof.
 pose proof (lin3v05_front.cnt_closed m) as H. pose proof (Nat.pow_nonzero 4 (m+2) ltac:(lia)) as P.
 unfold cntA in *. revert H P. generalize (lin3e137_cnt.kL m) (4^(m+2)). intros a b. destruct (Nat.even m);intros;lia.
Qed.
End lin3w10_size.

Module lin3v11_rear.
(* Meet an unswept rear, then enter the next level. Depth i counts
   caller rows beyond the first two, starting at zero for level 6. *)
(* The bound on the next gap starts at the actual depth, including zero. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e221_loop lin3e35_kap lin3e476_step lin3e584_plan lin3e626_kind lin3e740_train lin3e740_test lin3e96_ind
 lin3e358_entry lin3e111_conv lin3e757_bound lin3e608_fold lin3e107_cfold lin3e91_sweep lin3h84_ice lin3e93_sweep.
Local Notation lower := lin3zh0_arrive.lower.
Local Notation ent := lin3v05_end.entAt.
Local Opaque altitude p4.
Definition bounds m i P q p :=
 let k:=level m in let e:=altitude k i in
 trainRoom P q p /\ 66<=q /\ P+8<=e /\
 lower k i+20<=q+p+2 /\ q+p+5+5<=e.

(* On the blank tape the terminal register kind fixes the head count.
   The three physical endings leave the same six-cell marker. The last
   sweep spends at most six cells beyond its linear cost. *)
Lemma terminal m s W G t obj len k Hd u I :
 let T:=mass s W G t len in
 let V:=(I+Z.of_nat (length Hd)*p4 (S u))%Z in
 64<=u -> length Hd=(match k with K1=>0 | _=>1 end) ->
 lin3e82_word.hok Hd=true -> (12*Z.of_nat u+12<=I+lin3e82_word.hv Hd*p4 (S u))%Z ->
 Rep s W G -> StepOKC s obj len (k,Hd,u,I) ->
 exists (side:Far) bare v a,
   v<=u<=S v /\
   (exists X,lin3e25_body.Fin X /\ right_at (ic:=side) bare v=lin3c3_marker.mk6 *> X) /\
   counted m s W G t obj -[tm]->+ lin3d38_level0.Barr0
     (lin3e23_body.retS (List.map N.to_nat (lin3e84_seq.pinchK m))
        ([S0]^^(N.to_nat a) *> right_at (ic:=side) bare v)) /\
   (Z.of_nat T+V-4*Z.of_nat u-6<=Z.of_N a<=Z.of_nat T+V)%Z.
Proof.
 intros T V U Len H Cost Rep0 Run. unfold T,V,mass.
 destruct k;destruct Hd as [|h [|j hs]];cbn [length] in Len;try discriminate.
 - destruct u as [|u];[lia|]. apply Nat.leb_le in H. cbn [lin3e82_word.hv] in Cost.
   destruct (lin3e136_fs.death_E_blank s obj len (S u) I ltac:(lia) h Run ltac:(lia)
     W G Rep0 (Lpin m) t) as (X & Path & EX).
   assert (HX:2<=X) by (pose proof (p4_pos (S (S u)));nia).
   exists true,true,u,(N.of_nat (X-2)). split;[lia|]. split;[exact (ice_end u)|]. split.
   + replace (S u-1) with u in Path by lia.
     eapply evstep_progress_trans;[exact Path|]. rewrite Nat2N.id.
     exact (ice_walk X _ _ _ HX (pinchK_ge2 m)).
   + cbn [length]. lia.
 - cbn [lin3e82_word.hv] in Cost.
   destruct (lin3e472_return.freeze_return m u I s obj len W G t U ltac:(lia) Rep0 Run)
     as (a & E & Go).
   exists false,true,u,a. split;[lia|]. split;[exact (lin3e472_return.frozen_end u)|].
   split;[exact Go|]. cbn [length]. lia.
 - apply Nat.leb_le in H. cbn [lin3e82_word.hv] in Cost.
   destruct (lin3e608_exact.marker_exact m _ _ _ _ u _ W G t Rep0 Run H ltac:(lia) ltac:(lia))
     as (x & To & (A & B & C) & Pay).
   exists false,false,u,(aO 1 x). split;[lia|]. split;[exact (Fin_farS (FarO u) A)|].
   split;[exact (progress_trans _ _ _ _ To (sweepO_pinch m u 1 x A B C))|].
   cbn [length]. lia.
Qed.

(* Every rear gives a paid run and leaves a size in a three-cell band.
   This is the new cut, shared by the first and all later line endings. *)
Theorem contact r m i s p (R:list run) P q b M c :
 (1<=r)%Z -> level m=i+6 -> suffix s p=den R 0inf ->
 (forall one,s<>Swept one) -> bounds m i P q p ->
 (M<=p4 (altitude (level m) i-7))%Z ->
 lin3i03_meter.metAt M m (fun t=>lin3e727_six.funding r false P q b t) (den R) c ->
 exists dst,c -[tm]->+ dst /\ ent m i dst.
Proof.
 intros Rr K Sf Ns (Room & Q66 & EP & Low & High) Cap At.
 set (k:=level m) in *. set (e:=altitude k i) in *.
 assert (Q16:q+16<=e) by (pose proof (proj1 Room);lia).
 destruct (lin3i44_rear.met_releaseR r e M m P q b R c Rr Q16 Cap At)
   as (s0 & W & G & t & F & A & -> & Span).
 assert (OK:lin3f44_endv.farOKd s KE).
 { destruct s;cbn [lin3f44_endv.farOKd];[exact (Ns _ eq_refl)|discriminate|reflexivity|reflexivity]. }
 destruct Room as (L & D & Q & U).
 destruct (lin3f84_kind.far_end_d4 r P s 1 q b p s0 R ltac:(unfold lin3f10_guard.rOK;lia)
   L D Q66 U (le_n 1) OK Sf F) as
   (obj & len & a & r' & X & j & h & u & b' & Run & E & R' & X0 & Good & Size & Kind & _ & Len).
 pose proof (lin3zh0_arrive.lower_floor k i) as Width.
 pose proof (lin3i22_rear.paid_rear m u ltac:(fold k;lia)) as Pay.
 destruct (paid_exit r' X j h u b' a m (proj1 R') X0 ltac:(lia) Pay Good)
   as (Hd & I & -> & <- & H & Cost & Paid).
 assert (Head:length Hd=(match j with K1=>0 | _=>1 end)).
 { destruct s;cbn [lin3f83_kind.endKind] in Kind;try contradiction;
   destruct Kind as [-> HH];lia. }
 destruct (terminal m s0 W G t obj len j Hd u I ltac:(lia) Head H Cost A Run)
   as (side & bare & v & x & Size' & End & Step & Price).
 pose proof (lin3e216_room.compare_p4 (reserve_at bare v) (u-16)
   ltac:(unfold reserve_at;destruct bare;lia)) as Fuel.
 destruct (paid_death m x _ _ End (nonnegative_scale (reserve_at bare v)) ltac:(lia))
   as (gd & Go & Eg & Rm).
 pose proof (lin3e618_low.small_offset m u ltac:(fold k;lia)).
 pose proof (total_room P e (span s0 W G t) len u EP ltac:(lia) Span Len).
 assert (Up:(Z.of_nat gd<=p4 (e-3))%Z) by (unfold span,mass in *;lia).
 assert (Lo:lower k i+3<=reserve_at bare v) by (unfold reserve_at;destruct bare;lia).
 eexists. split.
 - unfold counted. rewrite <-E. exact (progress_trans _ _ _ _ Step Go).
 - exists side,bare,v,gd.
   unfold lin3zh0_arrive.entrance. fold k. split;[lia|].
   refine (conj Rm (conj eq_refl (conj eq_refl (conj Lo (conj _ Up))))).
   unfold lin3e618_range.sizeLimit. fold k e. destruct bare;lia.
Qed.

(* The recurring machine event. Keep no history in its description. *)
Definition rear m i c :=
 exists r s p R P q b M,
 (1<=r)%Z /\ level m=i+6 /\ suffix s p=den R 0inf /\
 (forall one,s<>Swept one) /\ bounds m i P q p /\
 (M<=p4 (altitude (level m) i-7))%Z /\
 lin3i03_meter.metAt M m (fun t=>lin3e727_six.funding r false P q b t) (den R) c.

Theorem enter m i c : rear m i c -> exists d, c -[tm]->+ d /\ ent m i d.
Proof.
 intros (r & s & p & R & P & q & b & M & H & K & Sf & Ns & B & Cap & At).
 exact (contact r m i s p R P q b M c H K Sf Ns B Cap At).
Qed.
End lin3v11_rear.

Module lin3v14_face.
Import lin3e221_loop lin3r_rules lin3e93_sweep.
Definition capF n i (M:Z) : Prop := (M<=p4 (lin3e584_plan.altitude (level (S n)) (S i)-7))%Z.
End lin3v14_face.

Module lin3x47_face.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e525_tick.
Definition paidBase P (g:N) (sv:lin3e257_budget.fields) (X:list run) : list run :=
 trailRuns [lin3e525_tick.sixGap P] (lin3e20_zone.runsA P (Some g) (lin3e729_slots.slotRuns P sv X)).
End lin3x47_face.
