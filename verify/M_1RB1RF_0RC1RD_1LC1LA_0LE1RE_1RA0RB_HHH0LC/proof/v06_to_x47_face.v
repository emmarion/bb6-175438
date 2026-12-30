(* 3 former files, each a module of its old name. *)
From L3 Require lin3i22_rear.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_f84_kind c6_to_z09_h2 d0_to_e18_cycle e107_to_e472_return e111_conv_to_int e112_to_e216_room e122_to_i44_rear
 e137_to_e293_walk e206_to_e618_low e22_to_e57_ev e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e318_to_i23_rows e450_to_xw2_fold e494_to_h10_route
 e50_to_e87_run e52_to_e52_e2 e556_to_i44_tape e623_to_w03_size e724_to_xv5_poly e74_to_e96_ind e83_to_e105_model e84_to_e734_frozen e93_to_e191_boundary f10_to_f10_stage f80_to_zh8_top.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v11_rear.
(* Meet an unswept rear, then enter the next level. Depth i counts
   caller rows beyond the first two, starting at zero for level 6. *)
(* The bound on the next gap starts at the actual depth, including zero. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e20_zone lin3e221_loop lin3e35_kap lin3e476_step lin3e584_plan lin3e626_kind lin3e740_train lin3e740_test lin3e96_ind
 lin3e358_entry lin3e111_conv lin3e757_bound lin3e608_fold lin3e107_cfold lin3e91_sweep lin3h84_ice lin3e93_sweep.
Local Notation lower := lin3zh0_arrive.lower.
Local Notation ent := lin3v05_end.entAt.
Local Opaque altitude p4.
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
   destruct (lin3e136_fs.death_blank s obj len (S u) I ltac:(lia) KE h Run ltac:(lia)
     W G Rep0 (Lpin m) t) as (X & Path & EX).
     cbn [e136_to_e608_balance.lin3e136_gap.tofs] in EX. apply progress_evstep in Path.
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

(* The recurring machine event. Keep no history in its description. *)
Definition rear m i c :=
 exists r s p R P q b M,
 (1<=r)%Z /\ level m=i+6 /\ suffix s p=den R 0inf /\
 (forall one,s<>Swept one) /\ lin3v05_end.endBounds m i P q p /\
 (M<=p4 (altitude (level m) i-7))%Z /\
 lin3i03_meter.metAt M m (fun t=>lin3e727_six.funding r false P q b t) (den R) c.

(* Lines and contacts reach the same marker, ten plus the number
   of rows. The gain at the front is seven, eight or nine cells. *)
Theorem finish n d w s p (R:list run) M q fl c :
 let k:=level n in let T:=lin3zh0_arrive.parentP k d in
 k=d+5 -> lin3i13_top.holdAt T w -> suffix s p=den R 0inf ->
 (forall one,s<>Swept one) -> lin3f49_tail.tailWidth k d p ->
 2*T<=q<=16*T -> (M<=p4 (altitude (level (S n)) d-7))%Z ->
 lin3i44_tape.atGM M (S n) (10+Z.of_nat (S d)) T (fl,3) q (runsZ T w R) c ->
 exists dst,c -[tm]->* dst /\ rear (S n) d dst.
Proof.
 intros k T K Hold Sf Ns Tail Win Cap At.
 set (r:=(10+Z.of_nat (S d))%Z) in *.
 assert (Rr:(1<=r<Z.of_nat T)%Z).
 { destruct (lin3v05_band.level_prices k d K) as (_ & HT & Hz & _).
   fold T in HT. unfold r. clear - HT Hz. lia. }
 destruct (lin3zh8_top.rear_word r M n T w R q 3 fl c Rr Hold (or_intror eq_refl) Win At)
   as (dst & bb & Run & Rear).
 set (y:=lin3zh8_top.rearHeight T q fl) in *.
 assert (Y:9*T+23<=y<=23*T+25).
 { unfold y,lin3zh8_top.rearHeight,Pnx. clear - Win. destruct fl;cbn [lin3f80_f74_low.pairGain];lia. }
 pose proof (proj2 (lin3v05_end.end_facts n d p K Tail) y Y) as Bounds.
 exists dst. split;[exact Run|]. exists (r+3)%Z,s,p,R. exists (PEof (Pnx T)),y,bb,M.
 split;[lia|]. split;[change (level (S n)) with (S k);lia|].
 exact (conj Sf (conj Ns (conj Bounds (conj Cap Rear)))).
Qed.

(* Every rear gives a paid run and leaves a size in a three-cell band. *)
Theorem enter m i c : rear m i c -> exists d,c -[tm]->+ d /\ ent m i d.
Proof.
 intros (r & s & p & R & P & q & b & M & Rr & K & Sf & Ns & (Room & Q66 & EP & Low & High) & Cap & At).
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
