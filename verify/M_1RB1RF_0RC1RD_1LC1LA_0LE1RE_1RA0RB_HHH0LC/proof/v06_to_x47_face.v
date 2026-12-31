(* 1 former files, each a module of its old name. *)
From L3 Require Import e131_to_f79_base b2_to_d1_level2 b2_to_s3_walk d0_to_e18_cycle c5_to_f84_kind e101_to_i18_meter e112_to_e216_room
 e122_to_i44_rear e136_to_e608_balance e206_to_e618_low e22_to_e57_ev e242_to_f44_endv e311_to_e525_entry e50_to_e87_run e52_to_e52_e2
 e556_to_i44_tape e623_to_w03_size e687_to_i18_cap e74_to_e96_ind e84_to_e734_frozen r_to_t_count.
From L3 Require lin3d38_level0 lin3e221_loop lin3e476_step lin3e82_word lin3e93_sweep lin3i22_rear lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3v11_rear.
(* Meet an unswept rear, then enter the next level. Level m+4 has
   m rows above its root. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e221_loop lin3e476_step lin3e626_kind lin3e740_test lin3e358_entry lin3e757_bound lin3e608_fold
 lin3e91_sweep lin3e93_sweep.
Local Notation lower := lin3zh0_arrive.lower.
Local Notation altitude := lin3zh0_arrive.altitude.
Local Opaque lin3zh0_arrive.altitude lin3zh0_arrive.lower p4.
(* The register behind the suffix runs onto the blank tape. It stops there, or it dies and leaves a train.
   The head then walks to the left end and back. Either way the word that is left begins with the
   same six-cell marker, and the last sweep spends at most six cells beyond its linear cost. *)
Lemma terminal m s W G t obj len k Hd v I :
 let T:=mass s W G t len in
 let V:=(I+Z.of_nat (length Hd)*p4 (S (S (S v))))%Z in
 62<=v -> length Hd=lin3e136_frz.exitHead 1 k ->
 (12*Z.of_nat (S (S v))+12<=I+lin3e82_word.hv Hd*p4 (S (S (S v))))%Z ->
 Rep s W G -> lin3f79_base.StepOKL s obj len (k,Hd,S (S v),I) ->
 exists a,
   counted m s W G t obj -[tm]->+ lin3d38_level0.Barr0
     (lin3e23_body.retS (List.map N.to_nat (lin3e84_seq.pinchK m)) ([S0]^^(N.to_nat a) *> right_at k v)) /\
   (Z.of_nat T+V-4*Z.of_nat (S (S v))-6<=Z.of_N a<=Z.of_nat T+V)%Z.
Proof.
 intros T V U Len Cost Rep0 Run. unfold T,V,mass. set (K:=List.map N.to_nat (lin3e84_seq.pinchK m)).
 assert (Ge:Forall (le 2) K) by exact (pinchK_ge2 m).
 assert (End:lin3e136_fs.endOK (k,Hd,S (S v),I)) by (destruct k;destruct Hd as [|h [|]];try discriminate Len;cbn in Cost |- *;lia).
 destruct (lin3e136_fs.blank_end s obj len _ Run End W G Rep0 0inf (K++lin3d24_leftend.KA) t) as (g & Path & EX).
 destruct Hd as [|h [|]];[| |destruct k;discriminate Len].
 - destruct k;try discriminate Len. exists (N.of_nat g).
   split;[|change (lin3e136_fs.endGap (K1,[],S (S v),I)) with (I-4*Z.of_nat (S (S v))-4-1)%Z in EX;cbn [length];lia]. rewrite Nat2N.id.
   pose proof (lin3d38_level0.leftend_ret_frame K (repeat lin3r_round.Tp (S g)) (right_at K1 v) Ge eq_refl) as Back.
   rewrite lin3e13_turn.rs_tl0_rep in Back. exact (progress_trans _ _ _ _ Path Back).
 - exists (N.of_nat (S g)). rewrite Nat2N.id.
   destruct k;try discriminate Len;(split;[|cbn [lin3e136_fs.endGap e136_to_e608_balance.lin3e136_gap.tofs length] in EX |- *;lia]);
    cbn [lin3e136_fs.endCfg] in Path;unfold lin3t_round.CHr in Path;rewrite lin3w_episodes.rs_rep_nil in Path;
    exact (progress_trans _ _ _ _ Path (lin3h84_ice.ice_walk (3+g) K _ _ (Nat.le_add_r 2 (S g)) Ge)).
Qed.

(* The recurring machine event. Keep no history in its description. *)
Definition rear m c :=
 exists s p R P,
 suffix s p=den R 0inf /\
 lin3i03_meter.metS m (fun t=>exists q b,lin3v05_end.endBounds m P q p /\ lin3e727_six.funding (Z.of_nat P) false P q b t) (den R) c.

(* Every rear gives a paid run and leaves a size in a three-cell band. *)
Theorem enter m c : rear m c -> exists d,c -[tm]->+ d /\ exists v,lin3zh0_arrive.entrance m v d.
Proof.
 intros (s & p & R & P & Sf & (t0 & W0 & G0 & n0 & (q & b & (Room & _ & _ & Low & High) & Fund) & Met)).
 assert (K:level m=m+4) by (unfold level;lia).
 destruct (lin3zh0_arrive.heights (level m) m) as (Big & Width & Alt).
 set (r:=Z.of_nat P) in *. assert (Rr:(1<=r)%Z) by (pose proof (proj1 Room);pose proof (proj1 (proj2 Room));unfold r;lia).
 pose proof (lin3i18_cap.meter_limit m (altitude (level m) m) ltac:(lia)) as Cap.
 assert (At:lin3i03_meter.metAt (lin3i18_meter.startCap m) m (lin3e727_six.funding r false P q b) (den R) c)
   by (exists t0,W0,G0,n0;exact (conj Fund Met)).
 set (k:=level m) in *. set (e:=altitude k m) in *.
 assert (Q16:q+16<=e) by (pose proof (proj1 Room);lia).
 destruct (lin3i44_rear.met_releaseR r e _ m P q b R c Rr Q16 Cap At)
   as (s0 & W & G & t & F & A & -> & Span).
 destruct (lin3f84_kind.far_end_d4 r P s 1 q b p s0 R ltac:(lia)
   Room (le_n 1) Sf F) as
   (obj & len & a & j & u & b' & Run & E & Good & Size & Len).
 pose proof (lin3i22_rear.paid_rear m u ltac:(fold k;lia)) as Pay.
 destruct (paid_exit r (p4 P) j _ u b' a m Rr (lin3f27_link.p4_nonneg P) ltac:(lia) Pay Good)
   as (Hd & I & -> & Head & Cost & Paid).
 rewrite <-Head in Paid.
 destruct u as [|[|v]];[lia|lia|].
 destruct (terminal m s0 W G t obj len j Hd v I ltac:(lia) Head Cost A Run) as (x & Step & Price).
 pose proof (lin3e216_room.compare_p4 (lower k m+3) (S (S v)-16) ltac:(lia)) as Fuel.
 destruct (paid_death m x _ _ (lin3e491_instances.right_marker j v) (nonnegative_scale (lower k m+3)) ltac:(lia))
   as (gd & Go & Eg & Rm).
 pose proof (total_room e (span s0 W G t) len q (S (S v)) ltac:(lia) ltac:(lia) Span Len).
 assert (Up:(Z.of_nat gd<=p4 (e-3))%Z) by (unfold span,mass in *;lia).
 eexists. split.
 - unfold counted. rewrite <-E. exact (progress_trans _ _ _ _ Step Go).
 - exists v. unfold lin3zh0_arrive.entrance. fold k. fold e.
   split;[lia|]. split;[lia|]. exists j,gd. exact (conj Up (conj Rm eq_refl)).
Qed.

End lin3v11_rear.
