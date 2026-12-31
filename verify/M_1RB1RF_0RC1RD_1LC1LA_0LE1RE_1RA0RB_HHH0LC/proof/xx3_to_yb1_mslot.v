(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e724_to_xv5_poly c5_to_xv5_slot landing d0_to_e18_cycle e108_to_xv8_fall e110_to_e766_turn e111_conv_to_int e134_to_i06_rear
 e15_to_e17_bval e221_to_e308_gate e237_to_xx0_contact e318_to_i23_rows e37_to_e127_toti e39_to_w48_pow e556_to_i44_tape e573_to_e601_four
 e702_to_xd9_head e726_to_xu2_inst e768_to_ya5_kstop e772_bounds_to_bounds e774_to_e775_base e774_to_xu9_res e9_to_e16_pi exi_to_xx3_fit
 h95_to_xx3_read xe2_to_xy4_adic xy4_to_xz6_num e112_to_e216_room e270_to_e615_leaf.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation endRes := lin3e714_step.endRes.
Local Notation fitF := lin3xx3_fit.fitF.

Module lin3xx3_deep.
(* Above every strip the register dies after P - f drops, and leaves its train in front of the rest of the old one. *)
Import List lin3e17_law lin3e772_index lin3e775_seed lin3xu2_core lin3b1_jump lin3e38_sz lin3e774_residue lin3xu2_seed lin3xu9_cast lin3xu9_mark.
Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Definition fallBounds P f x :=
 let '(ws,(q,n,T,v)):=cascadeH P (P-f-1)%nat x in
 length (sixLabel P::ws)=(P-f)%nat /\ (f+1<=n<=P)%nat /\ (q+n=P+f)%nat /\ Forall (fun m=>scale f+2<=m<=64*scale P) (ws++[v]) /\
 scale f<= -T-8*Z.of_N (LpN q)-6<=64*scale P /\ (-T-8*Z.of_N (LpN q)-6) mod 4=2.
Lemma all_fell P f x : fallBounds P f x ->
 let '(_,(q,_,T,_)):=cascadeH P (P-f-1)%nat x in fellAll q T.
Proof.
 unfold fallBounds. destruct (cascadeH P (P-f-1)%nat x) as [ws [[[q n] T] v]].
 intros (_ & _ & _ & _ & A & _). unfold fellAll. pose proof (scale_pos f). lia.
Qed.
(* The marker bounds, residue and amount left for the train are
   consequences of the same cascade. The price may lie near no rung:
   then no remainder is smaller than the floor. A row knows this from
   its residue (lin3xz3_num.above_empty), a block from its size. *)
Definition clearRungs P f x := forall t,(t<P)%nat ->
 ~(8*scale (P-t)-160*scale (f+t)<scale t*(15*chargeAt P x-512*scale P)<8*scale (P-t)+15*scale f+50).
Theorem deep_numbers P f h x : lin3xx3_fit.floorOK P f -> clearRungs P f x -> RegSz P ->
 apart P h x -> (h<f)%nat -> (exists a b G,highSlot P x a b G) ->
 512*scale P<15*chargeAt P x -> x<=9*scale P -> fallBounds P f x.
Proof.
 intros (_ & Fl1 & Fl2 & _) Clear R Win Hf0 (a & b & G & Sl) Hi X9.
 pose proof (proj1 (lin3xw4_res.window_width P h x Win)) as H2.
 pose proof Win as W.
 pose proof (proj1 R) as P0.
 assert (Fl3:(2*f<=P)%nat) by (pose proof (Nat.div_mod_eq P 2);lia).
 pose proof (n_A P R) as NA. pose proof (A_big P R) as Bg.
 change (4^Z.of_nat P) with (scale P) in *.
 pose proof (scale_pos f) as H0. pose proof (scale_mono f P ltac:(lia)) as Hf.
 pose proof (beyond_strip P (S (P-f-1)) x ltac:(lia) Hi) as Top.
 pose proof (visitHG P h x a b G (P-f-1) H2 ltac:(lia) W Sl Top) as V.
 unfold fallBounds. destruct (cascadeH P (P-f-1)%nat x) as [ws [[[q n] T] v]].
 destruct V as [(F & St & (Ed & T4) & _) Read].
 destruct (label_bounds P (S (P-f-1)) x f (64*scale P) ws v R ltac:(lia)
   Top X9 ltac:(lia) Read) as (_ & All).
 destruct F as (Len & _ & _ & N & Q & _). replace (S (P-f-1)%nat) with (P-f)%nat in * by (clear - Fl3 P0;lia). assert (Qe:(q+n=P+f)%nat) by lia.
 pose proof (LpN_Z q) as Lq. fold (scale (S q)) in Lq. rewrite scaleS in Lq.
 assert (Deep:scale f<= -T-8*Z.of_N (LpN q)-6).
 { apply Z.nlt_ge. intro Not.
   apply (Clear (P-n)%nat ltac:(lia)).
   destruct St as (_ & (_ & _ & E) & Ng & _). pose proof (raise_closed (P-f)%nat P ltac:(lia)) as A.
   replace (P-(P-n))%nat with n by lia.
   replace (f+(P-n))%nat with q by lia.
   replace (S P-(P-f))%nat with (S f) in A by lia. rewrite !scaleS in A.
   (* The raised price and the length of the train have the same
      term 160·4^q. It cancels from the upper bound. *)
   assert (Eq:15*T-8*scale n= -(scale (P-n)*(15*chargeAt P x-512*scale P))-160*scale q).
   { rewrite E. unfold lowStart.
     replace (15*(24*scale P-chargeAt P x+raise P (P-f)%nat)-8*scale P)
       with (512*scale P-15*chargeAt P x-160*scale f) by lia.
     replace q with (P-n+f)%nat by lia. rewrite scale_add. ring. }
   unfold marginSize in Ng. clear - Eq Lq Ng Not. lia. }
 assert (Nl:(f+1<=n)%nat).
 { destruct Ed as [->|Ed];[lia|]. rewrite scaleS in Ed. destruct (le_lt_dec (f+1) n) as [Y|Y];[exact Y|exfalso].
   assert (Mn:scale (S n)<=scale q) by (apply scale_mono;lia). rewrite scaleS in Mn. lia. }
 split;[exact Len|]. split;[(clear - N Nl;lia)|]. split;[exact Qe|]. split;[exact All|]. split;[split;[exact Deep|]|].
 - destruct Ed as [->|Ed].
   + destruct St as (_ & (_ & _ & Tr) & _). replace (P-P)%nat with 0%nat in Tr by (clear - Nl;lia). change (scale 0) with 1 in Tr. pose proof (raise_nonneg (P-f)%nat P) as Rn. unfold lowStart,chargeAt in Tr. lia.
   + rewrite scaleS in Ed. pose proof (scale_mono n P ltac:(clear - N;lia)). lia.
 - clear - T4. lia.
Qed.
End lin3xx3_deep.

Module lin3xx3_fall.
(* The tape after P - f drops, from its numbers: P - f + 2 markers, the six-gap marker first, that end on residue 2, a train, a payment of
   residue 2, a second train. All payments lie between the floor and 64 X, for a row and for a block. *)
Import lin3e20_zone lin3e525_tick lin3b1_jump lin3e227_upper lin3e774_residue lin3xu2_core lin3xu2_row.
Local Open Scope list_scope. Local Open Scope nat_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Opaque lin3e93_sweep.p4 tollL LpN.
Definition paidMarker P f (g:N) := (p4 f<=Z.of_N g<=64*p4 P)%Z.
Lemma paid_fit P f g : paidMarker P f g -> fitF P f g.
Proof. intros (A & B). pose proof (lin3e216_room.compare_p4 P (Pnx P) ltac:(unfold Pnx;lia)). unfold lin3xx3_fit.fitF. lia. Qed.
Lemma res2 z : (0<=z)%Z -> (z mod 4=2)%Z -> rN (Z.to_N z)=2.
Proof.
 intros Z0 Zm. unfold lin3e105_skel.rN. replace (Z.to_N z mod 4)%N with (Z.to_N (z mod 4)) by (rewrite Z2N.inj_mod by lia;reflexivity). rewrite Zm. reflexivity.
Qed.
Lemma fall_shape P f z : 1<=f -> 2*f<=P -> lin3xx3_deep.fallBounds P f z ->
 exists gs J n r0,Forall (paidMarker P f) (sixGap P::gs) /\ (forall c,endRes c (sixGap P::gs)=2) /\ 1<=J<=P /\ f+1<=n<=P /\ length gs+J+n=2*P+1 /\
  (paidMarker P f r0 /\ rN r0=2) /\
  forall g X,leanBack P (P-f-1) z g X=trailRuns (sixGap P::gs) (runsA J (Some r0) (runsA n (Some g) X)).
Proof.
 intros F1 F2 Nm. unfold lin3xx3_deep.fallBounds in Nm.
 destruct (cascadeH P (P-f-1) z) as [ws [[[q n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm).
 pose proof (scale_pos f) as H1.
 assert (Hs:forall j,p4 j=scale j) by (intro j;apply lin3xv7_root.p4_scale).
 assert (Six:forall j,f<=j<=P -> paidMarker P f (sixGap j)).
 { intros j J. pose proof (lin3e17_law.LpN_Z j) as L. fold (scale (S j)) in L. rewrite scaleS in L.
   pose proof (lin3xu9_mark.scale_mono f j (proj1 J)). pose proof (lin3xu9_mark.scale_mono j P (proj2 J)).
   unfold paidMarker,lin3e525_tick.sixGap. rewrite !Hs. lia. }
 assert (Tk:Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)=sixGap q) by (rewrite <-lin3xe3_bottom.six_as;lia).
 assert (Hd:Z.to_N (sixLabel P-2)=sixGap P) by (unfold sixLabel,lin3e525_tick.sixGap;lia).
 exists (List.map (fun m=>Z.to_N (m-2)%Z) (ws++[v])++[sixGap q])%list,q,n,(Z.to_N (-T-8*Z.of_N (LpN q)-6)).
 split.
 { constructor;[apply Six;lia|]. apply Forall_app. split;[|constructor;[apply Six;lia|constructor]].
   apply Forall_map. eapply Forall_impl;[|exact All]. intros m Hm. cbv beta in Hm. unfold paidMarker. rewrite !Hs. lia. }
 split;[intro c;rewrite app_comm_cons,lin3e714_step.endRes_snoc;exact (lin3e111_int.six_res q)|].
 split;[lia|]. split;[exact N|]. split;[rewrite !length_app,length_map,length_app;cbn [length] in *;lia|].
 split;[split;[unfold paidMarker;rewrite !Hs;lia|apply res2;[lia|exact Rm]]|].
 intros g X. unfold leanBack,dropped. rewrite Ec,Tk. cbn [app List.map]. rewrite Hd. reflexivity.
Qed.
Section Trains.
Variables (P f:nat) (g:N) (b:option N).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Big : N.to_nat 976<=P.
Hypothesis Fe : fitF P f g.
Hypothesis W : lin3xt2_read.wordAt P (rN g) b.
(* the tape after P - f drops, from its numbers *)
Theorem fall_read z : lin3xx3_deep.fallBounds P f z ->
 lin3ya4_miss1.visitRead P (fun X=>leanBack P (P-f-1) z g (runsB P b X)) (fun _=>lin3ya4_miss1.wordFront lin3f27_link.FV b).
Proof.
 intros Nm fr x X01 y s Y Lim Fr. pose proof Fo as (_ & Fl1 & Fl2 & _).
 destruct (fall_shape P f z ltac:(lia) ltac:(pose proof (Nat.div_mod_eq P 2);lia) Nm) as (gs & J & n & r0 & Fit & Le & Jb & Nb & Sum & (Rf & Rr) & Sh).
 apply (Forall_impl _ (paid_fit P f)) in Fit. apply paid_fit in Rf.
 destruct (lin3xx3_read.two_trains P f J n (sixGap P::gs) r0 g b Fo ltac:(discriminate) Fit Le ltac:(lia) Nb ltac:(cbn [length];lia) Rf Rr Fe W fr x X01 y s Y Lim Fr) as (o & l & e & y1 & Run & Mg & Y1 & D). exists o,l,e,y1. repeat (split;[assumption|]). intro X. rewrite Sh. exact (D X).
Qed.
End Trains.
End lin3xx3_fall.

Module lin3xx4_read.
(* A leaned visit leaves a leading train of size K. The price
   gap D is at least 8 L(f) and the landing ensures K > f.
   Thus every marker can use the same floor as the rest. *)
Import lin3e20_zone lin3e105_skel lin3e111_marg lin3e227_upper lin3e525_tick lin3e714_step lin3e93_sweep lin3f27_link lin3b1_jump.
Local Opaque p4 BQ tollL LpN.
Local Notation AP := lin3e9_unit.AP.
Local Notation scale := lin3e774_residue.scale.
(* One train or two, and then the older word. *)
Definition dropFront fr (a b:option N) :=
 lin3ya4_miss1.wordFront (match a with None=>lin3f23_read.behindTrain fr | Some _=>FV end) b.
Section Lean.
Variables (P f K:nat) (x:Z).
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis Rg : lin3e38_sz.RegSz P.
Hypothesis Lo : (AP P<x)%Z.
Hypothesis Hi : (x+8*Z.of_N (LpN f)<=tollL P)%Z.
Hypothesis KP : 1<=K<P.
Hypothesis Dk : (0<=lin3e108_end.UKg K-(lin3e108_end.UKg P-x))%Z.
Local Notation D := (tollL P-x)%Z.
Local Notation gs := (lin3xt2_read.tailGs P K x).
Lemma lead_fit : Forall (fitF P f) (sixGap P::gs).
Proof.
 pose proof (lin3e17_law.LpN_Z f) as Lf. fold (scale (S f)) in Lf.
 assert (Kh:f<K).
 { destruct (le_lt_dec K f) as [H|H];[exfalso|exact H].
   rewrite (lin3e108_end.UKg_gen K ltac:(lia)) in Dk.
   pose proof (lin3e17_law.LpN_Z K) as Lk. fold (scale (S K)) in Lk.
   pose proof (lin3xu9_mark.scale_mono (S K) (S f) ltac:(lia)). lia. }
 assert (Mid:(p4 f<=3*D+12<=64*p4 (Pnx P))%Z).
 { pose proof (lin3h78_wide.toll_form P Rg). pose proof (lin3h78_wide.ap_form P Rg).
   pose proof (lin3e216_room.compare_p4 P (Pnx P) ltac:(unfold Pnx;lia)) as Pu.
   rewrite lin3e774_residue.scaleS in Lf. change (4^Z.of_nat P)%Z with (scale P) in *.
   rewrite !lin3xv7_root.p4_scale in Pu|-*. pose proof (lin3e774_residue.scale_pos P). lia. }
 pose proof (proj1 (lin3xx3_read.six_fit P f K Fo ltac:(lia) ltac:(lia))) as Low. rewrite lin3xe3_bottom.six_val in Low.
 exact (lin3xt2_read.tail_fit P K x KP _ (p4 (Pnx P)) Low Mid (lin3e216_room.compare_p4 P (Pnx P) ltac:(unfold Pnx;lia))).
Qed.
Variable G:N.
Local Notation g := (Z.to_N (Z.of_N G-4*D-12)).
Hypothesis Rest : (p4 f<=Z.of_N G-4*D-12<=64*p4 (Pnx P))%Z.
Theorem read_slot a b : lin3ya4_miss1.slotOK P (G,a,b) ->
 lin3ya4_miss1.visitRead P (fun T=>trailRuns [sixGap P] (lin3e675_drop.leanRearG P x G K a b T)) (fun fr=>dropFront fr a b).
Proof.
 intros W. pose proof (proj1 Rg) as Big.
 pose proof (lin3xx3_fit.floor_le P f Fo) as Fl.
 pose proof (p4_nonneg f) as Pos.
 assert (Fit:fitF P f g) by (unfold lin3xx3_fit.fitF;rewrite Z2N.id;lia).
 pose proof (lin3e714_reserve.gap_res G D ltac:(lia)) as Res.
 destruct (lin3xt2_read.tail_shape P K x KP) as (Len & Lr).
 assert (Last:forall c,endRes c (sixGap P::gs)=2) by (intro c;apply Lr).
 apply lin3ya4_miss1.slot_size in W. destruct a as [y|].
 - destruct W as (R & (A & B)).
   assert (Nb:f+1<=P<=P) by
     (destruct Fo as (_ & _ & F & _);pose proof (Nat.div_mod_eq P 2);lia).
   exact (lin3xx3_read.two_trains P f K P (sixGap P::gs) g y b Fo ltac:(discriminate) lead_fit Last ltac:(lia) Nb ltac:(cbn [length];lia)
     Fit (eq_trans Res (eq_trans (f_equal rN R) (lin3e111_int.six_res P))) ltac:(unfold lin3xx3_fit.fitF;lia) B).
 - destruct W as (_ & W). rewrite <-Res in W. intros fr h H.
   replace (dropFront (settled fr) None b) with (dropFront fr None b) by (destruct fr;reflexivity).
   refine (lin3ya4_miss1.unit_word b _ _ _ (lin3exi_bottom.lead_read fr h P (p4 f) (sixGap P::gs) K g H ltac:(lia)
     (fun z=>lin3xx3_fit.cost_f P f z Fo) ltac:(discriminate) lead_fit Last ltac:(lia) Fit) H ltac:(lia) W _ _ _);
     cbn [length];rewrite Len;destruct fr,b;cbn [lin3ya4_miss1.wordWidth lin3f23_read.behindTrain];unfold lin3v23_word.wordGrowth;lia.
Qed.
End Lean.
(* The slots of the root and of the rows above it have the same four
   shapes. A gap that is the unit itself pays
   for the drop. A separate fee leaves the six-gap marker. *)
Lemma gap_fits P f y G a b : lin3e38_sz.RegSz P -> lin3xx3_fit.floorOK P f ->
 (AP P<y<tollL P)%Z -> lin3ya4_miss1.slotOK P (G,a,b) -> (a<>None -> (867*scale P<=100*y)%Z) ->
 (p4 f<=Z.of_N G-4*(tollL P-y)-12<=64*p4 (Pnx P))%Z.
Proof.
 intros Rg Fo Price Ok Fund.
 pose proof (lin3h78_wide.toll_form P Rg). pose proof (lin3h78_wide.ap_form P Rg).
 pose proof (lin3e38_sz.KR_R P Rg). pose proof (lin3e38_sz.L_A P Rg).
 pose proof (lin3xe3_bottom.six_val P). pose proof (lin3w11_rows.size_pow P (proj1 Rg)).
 pose proof (lin3xx3_fit.floor_size P f Fo).
 assert (Mo:(256*p4 P<=p4 (Pnx P))%Z).
 { rewrite !p4_eq. change 256%Z with (4^4)%Z. rewrite <-Z.pow_add_r by lia.
   apply Z.pow_le_mono_r;unfold Pnx;lia. }
 unfold scale in Fund. rewrite <-(p4_eq P) in *. pose proof (lin3ya4_miss1.unit_low P b).
 destruct a as [g|];cbn [lin3ya4_miss1.slotOK] in Ok.
 - specialize (Fund ltac:(discriminate)). rewrite (proj1 Ok). lia.
 - destruct Ok as (L & (_ & U) & _). lia.
Qed.
(* The amount that remains after a descent pays for reading.
   The same bound includes enough room to make the descent. *)
Import lin3e41_tow lin3e573_order.
Theorem lean_visit d r t m f G a b :
 let P:=dP d in let y:=valueAt d r t m in
 lin3e664_prefix.viable d r -> lin3e318_three.rapid d -> m<=t ->
 (forall i,i<m -> (dlo d<=valueAt d r t i<=AP P)%Z ->
    Lands P (valueAt d r t i)) ->
 lin3e316_wide.wide d -> (y mod lin3e9_inv.mZ (dh d)=dc d)%Z ->
 (AP P<y<tollL P)%Z -> lin3xz3_num.adicAt P f y ->
 lin3ya4_miss1.slotOK P (G,a,b) -> (a<>None -> (867*scale P<=100*y)%Z) ->
 exists B,(forall T,lin3e675_drop.rowTurn P (lin3e570_row.rowIn d r t) (lin3e594_prefix.saved d r t m) (lin3e729_slots.slotRuns P (G,a,b) T) (B T)) /\
   lin3ya4_miss1.visitRead P B (fun fr=>dropFront fr a b).
Proof.
 intros P y V Rp M Land Li Mk Price Ad W Fund.
 pose proof (proj1 Ad) as Fo. pose proof (proj1 (proj2 V)) as Rg.
 pose proof (gap_fits P f y G a b Rg Fo Price W Fund) as Rest.
 pose proof (lin3e695_drop.aligned_drop d y Li Mk Price) as Drop.
 assert (Room:lin3e675_drop.lean_room P y G).
 { pose proof (lin3xx3_fit.floor_size P f Fo). unfold lin3e675_drop.lean_room. lia. }
 exists (fun T=>trailRuns [sixGap P] (lin3e675_drop.leanRearG P y G (lin3e716_rear.fall d y) a b T)).
 split.
 { intro T. pose proof (lin3e695_edge.before_toll d r t m V Rp M (proj2 Price)) as Now.
   pose proof (lin3e669_scan.walked_at d r t m V M Now (fun i I=>Land i I (Now i I))) as Wk.
   pose proof (lin3e675_drop.lean_turn P _ _ (lin3e716_rear.fall d y) G a b T Wk) as Go. cbv zeta in Go.
   pose proof (proj1 (lin3e675_drop.saved_next d r t m (proj1 V) M)) as E. fold P y in E. rewrite E in Go.
   exact (Go (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj1 V)))) (lin3e664_prefix.floor_at d r t m V M)) Drop Room). }
 destruct Drop as [KP [Dk _]]. change (2<=lin3e716_rear.fall d y<P) in KP.
 assert (Hi:(y+8*Z.of_N (lin3b1_jump.LpN f)<=tollL P)%Z) by (destruct (lin3xz3_num.toll_gap P f y Ad _ (lin3h78_wide.toll_form P Rg));lia).
 exact (read_slot P f (lin3e716_rear.fall d y) y Fo Rg (proj1 Price) Hi ltac:(lia) (Z.le_trans 0 6 _ ltac:(lia) Dk) G Rest a b W).
Qed.
End lin3xx4_read.
