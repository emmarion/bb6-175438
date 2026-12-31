(* 1 former files, each a module of its old name. *)
From L3 Require lin3f40_gap.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import c5_to_c5_start c5_to_f84_kind d0_to_e18_cycle e112_to_e216_room e121_to_e202_path e201_to_e203_parent e209_to_zq_tail
 e221_to_e308_gate e225_to_e226_exit e22_to_e57_ev e235_to_x75_room e242_to_f44_endv e38_to_e239_charge e415_to_e415_join e573_to_e601_four
 e623_to_w03_size ex1_to_ya1_cond e37_to_e127_toti.
Unset Lia Cache. Unset Nia Cache.

Module lin3x06_line.
Import lin3r_rules lin3e221_loop lin3e20_zone lin3e223_place lin3i25_sizes.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
(* A level that starts with a gap which its death uses up, then a frozen
   register, then the gap G in front of a finite word R. G pays for every
   visit up to the height i. *)
Theorem first_register n i G R src : let e:=exitSize n in lin3e25_body.Fin R -> Nat.even n=false -> e+3<=i ->
 lin3e218_space.ample i G -> lin3f40_gap.DeathGap n G R src ->
 exists c,src -[tm]->+ c /\ lin3h13_start.registerAt true n e i G (lin3h09_side.wordRear R) c.
Proof.
 intros e F Odd Le Am. assert (K:5<=level n) by (unfold level;destruct n;[discriminate|lia]). intros (gd & Eg & ->). rewrite lin3f40_gap.next_front.
 assert (Sz:lin3e203_parent.sizeV (lin3e201_apply.t0 n)<=i).
 { pose proof (proj2 (proj2 (lin3e226_space.exit_scale n))) as D. unfold lin3e218_return.depth in D. lia. }
 pose proof (lin3h03_start.irr_start n gd G R Eg (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ 1024 ltac:(lia) (lin3e216_room.compare_p4 _ _ Sz)) Am)) as Start.
 exact (lin3i26_open.opened n G i R _ K F Start Le Am).
Qed.
Import lin3e636_base.
(* The same descent as at a regular opening, from the start of a line to
   the tenth visit of its contact row. It covers the first line, n=1. *)
Theorem line_ready n src : Nat.even n=false -> lin3v19_floor.lineStart n src ->
 exists dst,src -[tm]->+ dst /\ lin3e623_top.tenth true n (lin3f49_tail.tailWidth n) dst.
Proof.
 intros Odd Start. assert (K:level n=n+4) by (unfold level;lia). set (res:=lin3v19_floor.resOf n) in *.
 assert (Band:farE (level n) (exitSize n) n+3<=res) by exact (le_n _).
 set (k:=level n) in *. set (C:=Pnx (upperP k)). set (e:=exitSize n) in *.
 assert (Size:20<=e /\ e+n+8<=C /\ C+10<=2*e) by (apply (lin3zh0_arrive.height_room n);pose proof (exit_gap n) as G;change (4*e+22*lin3e35_kap.P0K k+38=4*C) in G;change (e+3*lin3e35_kap.P0K k+5<=C<=e+6*lin3e35_kap.P0K k+10);clear - G;lia).
 destruct (farE_balance k e n ltac:(lia)) as (Le & _).
 destruct Start as (G & kd & v & At & Am & HG & HW). pose proof (lin3v19_floor.line_high n v HW) as High.
 pose proof (lin3v17_lopen.line_bounds n v HW) as Fits. cbv zeta in Fits. destruct Fits as (V & Fit & He1 & He2 & Window).
 fold k e in Fit,He1,He2,Window. set (f:=farX k e n) in *.
 destruct (lin3e623_top.row_sizes k _ n (proj1 Size) ltac:(clear - Size;lia)) as (Scale & _).
 refine (lin3e623_top.ten_visits true n e (v+f) res G _ (lin3f49_tail.tailWidth n) src Size
   ltac:(change (2*lin3e38_lvl.PL k (2+n)+7<=v+f /\ v+f+7<=Pnx (lin3e38_lvl.PL k (2+n)));lia) Band
   (lin3h13_words.word_contacts _ (lin3h23_blank.finite_line kd v)) _ ltac:(intros x X;apply Window;cbv zeta in X;fold k in X;lia)
   (first_register n res G _ src (lin3h23_blank.finite_line kd v) Odd ltac:(fold e;lia) Am At)).
 assert (CapB:(Z.of_nat G<=lin3e93_sweep.p4 (f-3))%Z).
 { pose proof (lin3e216_room.compare_p4 (v+12+1) (f-3) ltac:(lia)) as P. rewrite lin3e93_sweep.p4plus in P. change (lin3e93_sweep.p4 1) with 4%Z in P.
   destruct (lin3e226_space.exit_scale n) as (_ & C1 & D & _). fold e k in C1,D.
   pose proof (lin3e38_lvk.p4_lin (v+12) ltac:(lia)) as L. rewrite <-lin3e93_sweep.p4_eq in L. clear - C1 D Band Le High HG P L. lia. }
 fold k. intros g I B l x (Low & Top) Mid Sum Hold. set (h:=farE k e n) in *. rewrite lin3h13_words.power_unit in Low.
 destruct (lin3h09_side.fin_word (lin3h23_blank.lineTail kd v) true h g (lin3h23_blank.finite_line kd v)) as (R & Rep).
 rewrite Rep in Hold. unfold lin3h09_side.wordRear in Rep.
 replace h with (S (S (h-2))) in Rep by lia.
 pose proof (lin3e216_room.compare_p4 (h-2) h ltac:(lia)). pose proof (lin3e93_sweep.four_pos h).
 change f with (3+lin3e233_train.z3 (S (lin3e38_lvl.PL k (2+n))) (h-2)) in CapB. rewrite (Nat.add_comm 3),Nat.add_sub in CapB.
 exact (lin3h21_fail.line_leaf kd _ (h-2) _ _ g v R l x Scale V ltac:(change (v+5<=f<=2*v);lia) ltac:(lia) Rep Mid Sum Hold).
Qed.
End lin3x06_line.
