From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e227_upper lin3e671_law lin3e83_law lin3e27_geo lin3e573_order.
From L3 Require lin3e786_fields lin3x05_guard lin3exf_root lin3exf_size lin3exg_edge lin3exg_class lin3xe3_num lin3xe3_root lin3exi_root lin3exi_bottom lin3exi_walk lin3e9_unit lin3e108_end lin3e20_zone.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3exi_o2 (exploration).  THE PART OF THE ROOT GAP O2 WITH A LEAN ROOT LAW, IN INTEGERS, k A VARIABLE (notation of lin3exg_o2).
   V = lam1 2^32 2^p_k, U = Ex paired^a Y_k, odd date C = 2a+1; O2 : 4 V < mu U <= (32/3) V.
     roomy_iff : lin3exi_root.roomy k <-> 26 V < 3 mu U <= 32 V                 (x/4^P in (26/3, 32/3]): the exact domain of root_leanU
     o2_lean   : in that interval, at either odd date, the root step
     o2_left   : O2 minus roomy = (4, 26/3];  with the band of level 148 (C = 3 mod 4) removed: (4, 8.63] and (8.656, 26/3]
     band_of   : 867 V < 100 mu U, 50 mu U <= 533 V -> the reading band lin3exi_bottom.leanBand *)
Notation lam1 := 68317413375.
Notation mu := (muL lam2).
Notation XR := lin3exf_root.XR.
Notation Ex := lin3exg_edge.Ex.
Notation rwinx := lin3exg_class.rwinx.
Notation rgapx := lin3exg_class.rgapx.
Local Opaque rootDate valueAt upperP pK lin3e9_unit.AP tollL.
Definition inRoom (A X:Z) : Prop := 26*(lam1*2^32*A)<3*mu*Ex*X /\ 3*mu*Ex*X<=32*(lam1*2^32*A).
(* the band of level 148, literally lin3exg_o2.inLean2 (that file is not imported: its .vo in the tree is older than its source) *)
Definition inLean2 (A X:Z) : Prop := 863*(lam1*2^32*A)<100*mu*Ex*X /\ 125*mu*Ex*X<=1082*(lam1*2^32*A).
Definition inBand (A X:Z) : Prop := 867*(lam1*2^32*A)<100*mu*Ex*X /\ 50*mu*Ex*X<=533*(lam1*2^32*A).
Section At.
Variables (k:nat) (a:Z).
Hypotheses (K:(7<=k)%nat) (A0:0<=a) (W:rwinx false (2^pK k) (XR k a)).
Local Notation V := (lam1*2^32*2^pK k).
Local Notation P := (Z.of_nat (upperP k)).
Local Notation x := (lin3x05_guard.contact k).
Lemma edge_c d n T : 1<=d<=2000 -> 1<=n<=2000 -> Z.abs (d*T-n*4^P)<=100*P+100 -> (x<=T <-> d*mu*Ex*XR k a<=n*V).
Proof. exact (lin3exg_class.top_edge k a false K A0 W d n T). Qed.
Lemma vpos : 0<V.
Proof using K. assert (0<2^pK k) by (apply Z.pow_pos_nonneg;[lia|pose proof (lin3exf_size.p_big k K);lia]). lia. Qed.
Lemma toll_near : 976<=P /\ Z.abs (3*tollL (upperP k)-32*4^P)<=100*P /\ Z.of_N (lin3e525_tick.sixGap (upperP k))=8*4^P-2.
Proof using K.
 pose proof (lin3xe3_root.big_up k K) as B. destruct (lin3exi_bottom.size_facts _ B) as (w & _ & _ & _ & T1 & T2 & S0). rewrite lin3e93_sweep.p4_eq in T1,T2,S0. lia.
Qed.
Theorem roomy_iff : lin3exi_root.roomy k <-> inRoom (2^pK k) (XR k a).
Proof.
 unfold lin3exi_root.roomy,lin3xe3_num.overrun,inRoom. destruct toll_near as (B & T & S0). rewrite S0.
 pose proof (edge_c 3 26 ((4*tollL (upperP k)+13-8*4^P)/4)) as E1.
 pose proof (edge_c 3 32 (tollL (upperP k)-1) ltac:(lia) ltac:(lia) ltac:(lia)) as E2.
 pose proof (Z.div_mod (4*tollL (upperP k)+13-8*4^P) 4 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (4*tollL (upperP k)+13-8*4^P) 4 ltac:(lia)) as M.
 set (q:=(4*tollL (upperP k)+13-8*4^P)/4) in *. specialize (E1 ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem band_of : inBand (2^pK k) (XR k a) -> lin3exi_bottom.leanBand k.
Proof.
 unfold inBand,lin3exi_bottom.leanBand. cbv zeta. destruct toll_near as (B & _).
 set (T1:=(867*4^P-1)/100). pose proof (Z.div_mod (867*4^P-1) 100 ltac:(lia)) as D1. pose proof (Z.mod_pos_bound (867*4^P-1) 100 ltac:(lia)) as M1. fold T1 in D1.
 set (T2:=(533*4^P)/50). pose proof (Z.div_mod (533*4^P) 50 ltac:(lia)) as D2. pose proof (Z.mod_pos_bound (533*4^P) 50 ltac:(lia)) as M2. fold T2 in D2.
 pose proof (edge_c 100 867 T1 ltac:(lia) ltac:(lia) ltac:(lia)) as E1. pose proof (edge_c 50 533 T2 ltac:(lia) ltac:(lia) ltac:(lia)) as E2. lia.
Qed.
Ltac nrm := pose proof vpos;
 replace (100*mu*Ex*XR k a) with (100*(mu*Ex*XR k a)) by ring; replace (125*mu*Ex*XR k a) with (125*(mu*Ex*XR k a)) by ring;
 replace (50*mu*Ex*XR k a) with (50*(mu*Ex*XR k a)) by ring; replace (3*mu*Ex*XR k a) with (3*(mu*Ex*XR k a)) by ring.
Theorem o2_left : rgapx false (2^pK k) (XR k a) <-> inRoom (2^pK k) (XR k a) \/ (4*V<mu*Ex*XR k a /\ 3*mu*Ex*XR k a<=26*V).
Proof using K. unfold inRoom,rgapx. nrm. lia. Qed.
Theorem o2_left3 : rgapx false (2^pK k) (XR k a) <->
 inRoom (2^pK k) (XR k a) \/ inLean2 (2^pK k) (XR k a) \/ (4*V<mu*Ex*XR k a /\ 100*mu*Ex*XR k a<=863*V) \/ (1082*V<125*mu*Ex*XR k a /\ 3*mu*Ex*XR k a<=26*V).
Proof using K. unfold inRoom,rgapx,inLean2. nrm. lia. Qed.
End At.
Lemma band_in_o2 k a : (7<=k)%nat -> inBand (2^pK k) (XR k a) -> rgapx false (2^pK k) (XR k a).
Proof.
 intros K H. pose proof (vpos k K). unfold inBand,rgapx in *.
 replace (100*mu*Ex*XR k a) with (100*(mu*Ex*XR k a)) in H by ring. replace (50*mu*Ex*XR k a) with (50*(mu*Ex*XR k a)) in H by ring. replace (3*mu*Ex*XR k a) with (3*(mu*Ex*XR k a)) by ring. lia.
Qed.
Theorem o2_lean n U c a : let k:=level n in (7<=k)%nat -> 0<=a -> rwinx false (2^pK k) (XR k a) -> inRoom (2^pK k) (XR k a) ->
 lin3e786_fields.atRoot n U c -> exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (lin3exi_root.leanBottom k U) dst.
Proof.
 intros k K A0 W B H. exact (lin3exi_root.root_leanU n U c K (lin3exg_class.c_even k a false K A0 W) (proj2 (roomy_iff k a K A0 W) B) H).
Qed.
