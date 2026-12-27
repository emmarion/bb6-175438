From L3 Require Import b2_to_e25_far2 e105_to_e707_train e111_to_e612_bound e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e202_to_i05_turn
 e20_to_ex5_tie e232_to_e493_land e259_to_i38_budget e307_to_xi2_seed e30_to_e40_chk e343_to_e695_law e437_to_e566_core e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e491_to_e706_join e549_to_i12_two e565_to_exv_law e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit
 e674_to_i47_put e708_to_x04_series e714_to_x04_gap e715_to_v19_ctwo e736_to_x05_slot e742_to_v05_band e756_to_i22_rear e764_to_xy4_read
 e772_to_xu8_three e774_to_xy4_slot2 e786_to_v10_fold e84_to_e714_step ex1_to_ya1_cond ex4_to_xf1_pass ex7_to_ya4_car2 exv_to_yb1_paid f14_to_v07_marg
 f14_to_v16_word f17_to_h93_rows f29_to_v23_size i04_to_v06_grow v18_to_xf4_cut v19_to_w37_seed w22_to_xh1_guard x11_to_xx1_num x48_to_xt6_reg
 xi2_to_xt2_prod xi2_to_xu0_walk xq3_to_ya4_car3 xs7_to_xw4_visit xv4_to_ya4_high0 xv5_to_ya6_two xv7_to_ya6_class xw1_to_xx7_cover xw5_to_ya5_stops
 xy4_to_zh5_dates xy6_prod_to_prod xy6_to_ze2_read ya4_to_ya4_wide1 ya6_one_to_three.
From BusyCoq Require BB62 TM.
From L3 Require lin3w11_size lin3xy6_walk lin3e705_end lin3e572_depth lin3ya4_again0 lin3ya6_gone lin3e93_sweep.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3e221_loop lin3e41_tow lin3e35_kap lin3e27_geo.
Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state lin3xu0_arr lin3e223_place lin3xv6_kind
 lin3xv6_link lin3e35_kap lin3e27_geo lin3xx7_state lin3xv4_state.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt lin3e671_law.rootDate.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation upperP := lin3e223_place.upperP.
Local Notation lowRoot8 := lin3ya4_cover8.lowRoot8.
Local Notation HeadAt := lin3xy6_prod.HeadAt.
(* Stop, root and row two of the child as one argument, by the kind of row two.
   head_plain : row two does not lean and does not carry: HeadAt at every root.
   head_lean : row two leans: HeadAt, or the root is lowRoot8. *)
Section Head.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 1<=z.
Let Z1 : 1<=z := Z2.
Hypothesis K4 : k mod 4=0.
Lemma k7h : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma far2 : rU k 0+5<=rM k 0.
Proof. exact (lin3xy1_near.two_far k ltac:(clear -Kz Z2;lia)). Qed.
(* A stop for every rear, and root and row two. *)
Theorem from_part : lin3ya4_three3.HeadPart n0 -> HeadAt n0.
Proof.
 intro H. destruct (lin3ya4_cover8.rear_all n0 z Kz K4) as (hh & cb & St). destruct (H hh cb St) as (TD & mg & fr & Mg & Site & Hd). destruct St as (Sz & _).
 do 8 eexists. split;[exact Mg|]. split;[exact Sz|]. split;[|split;[exact Site|exact Hd]]. apply le_n.
Qed.
(* From the older form of the three arguments. *)
Theorem from_kid fi la lb mg fr : (22<=mg<=23)%Z -> lin3e786_test.secondOK k=true -> lin3ya4_prop.HeadK n fi la lb mg fr -> HeadAt n0.
Proof.
 intros Mg Ok Hd. pose proof k7h as K. destruct (lin3ya5_stops.kid_stop n z Kz K4 (lin3ya1_gaps.scale64 k (PeanoNat.Nat.lt_le_incl _ _ K))) as (hh & cb & St).
 destruct (lin3ya4_prop.stop_all n fi hh cb St) as (S1 & S2 & S3).
 assert (Fin:forall TD rc,lin3xs4_kid.sizes n hh cb -> rc<=6*P+18 -> lin3ya4_gen.SiteG n TD -> lin3w37_chain.childHeadX la lb n TD hh rc cb mg fr -> HeadAt n0).
 { intros TD rc Sz Rc Site H. do 8 eexists. exact (conj Mg (conj Sz (conj Rc (conj Site H)))). }
 destruct Hd as [(RC & Sg & H)|[(Od & Ca & Og & En & H)|(Fb & Fi & H)]].
 - destruct (S1 RC Sg) as (Sz & TD & Law & Stop). destruct (H TD hh cb Sz Stop) as (rc & Rc & H'). refine (Fin TD rc Sz _ (lin3ya4_gen.site_plain n TD K Ok RC Law) H'). clear -Rc. lia.
 - destruct (S2 Od Ca Og) as (Sz & TD & Law & Stop). destruct (H TD hh cb Sz Stop) as (rc & Rc & H'). exact (Fin TD rc Sz Rc (lin3ya4_gen.site_occ n TD K Ok En Law) H').
 - destruct (S3 Fb Fi) as (Sz & TD & Law & Stop). destruct (H TD hh cb Sz Stop) as (rc & Rc & H'). refine (Fin TD rc Sz _ (lin3ya4_gen.site_plain n TD K Ok (or_introl Fi) Law) H'). clear -Rc. lia.
Qed.
Theorem head_plain : Good k 0 -> kindOf k 0<>Carry -> HeadAt n0.
Proof.
 intros G Nc. pose proof k7h as K. pose proof far2 as Far. destruct (lin3ya4_cover8.root_kinds8 n0 z Kz Z2 K4) as [(u & B & f & lo & Ra)|[(M & H)|T]].
 - exact (from_part (lin3ya4_three3.part_any n0 z Kz Z1 K4 u B f lo Ra G Nc Far)).
 - exact (from_part (lin3ya4_three3.part_late n0 z Kz Z1 K4 M H G Nc Far)).
 - destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & C20 & Cq & Big). pose proof (lin3xw1_two.two_ok k K G Nc Far) as S2. destruct (lin3xw1_two.two_kid n z Kz G Nc Far) as (mg & fr3 & Mg & Two).
   assert (Fin:forall fi,(exists fr,lin3ya4_prop.RootKid n fi fr) -> HeadAt n0) by (intros fi (fr & Ro);exact (from_kid fi _ _ mg fr3 Mg S2 (lin3ya4_prop.head_split n z fi fr mg fr3 Kz Ro (Two fr)))).
   destruct T as [(F & _)|(NF & T)];[exact (Fin true (lin3ya4_prop.root_first n K C12 Cq F))|]. destruct T as [T|(Ev & XA)].
   + assert (Fl:lin3e696_last.rootFull k C) by (unfold lin3e696_last.rootFull;cbv zeta;rewrite lin3i08_join.root_scale;exact T).
     apply (Fin false). apply (lin3ya4_prop.root_extra n false K C12 Cq NF Fl).
     destruct (lin3ya4_prop.mod4 C) as [M|[M|[M|M]]];[exfalso|left;exact M|exfalso|right;exact M].
     all:apply NF;left;unfold lin3e696_last.rootFull in Fl;cbv zeta in Fl;rewrite (lin3xw1_cover.even_marker n0 z) in Fl;[exact Fl|exact Kz|exact (Nat.lt_le_incl _ _ Z1)|].
     all:pose proof (Nat.div_mod_eq C 4) as D4;rewrite M in D4;symmetry.
     * apply (Nat.mod_unique C 2 (2*(C/4)) 0);[clear;lia|clear -D4;lia].
     * apply (Nat.mod_unique C 2 (2*(C/4)+1) 0);[clear;lia|clear -D4;lia].
   + apply (Fin false). apply (lin3ya4_prop.root_void n false K C12 Cq (conj Ev XA)). clear -Ev. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). lia.
Qed.
Theorem head_lean : lin3ya6_lcover.GoodE k 0 -> lin3ya6_lcover.leans k 0 -> HeadAt n0 \/ lowRoot8 k.
Proof. intros G L. destruct (lin3ya4_cover8.head_eight n0 z Kz Z2 K4 G (or_introl L)) as [H|H];[left;exact (from_part H)|right;exact H]. Qed.
End Head.
