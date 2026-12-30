(* 4 former files, each a module of its old name. *)
From L3 Require lin3w11_mass.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_c5_start c5_to_f84_kind c5_to_i31_laws c5_to_xv5_slot d0_to_e18_cycle e110_to_e766_turn e112_to_e216_room
 e121_to_e202_path e122_to_i44_rear e134_to_i06_rear e136_to_e608_balance e137_to_e293_walk e15_to_e17_bval e197_to_e356_size e201_to_e203_parent e206_to_e618_low e209_to_zq_tail
 e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e22_to_e57_ev e235_to_x75_room e237_to_xx0_contact e242_to_f44_endv e270_to_e615_leaf e27_to_e38_up
 e305_to_e311_small e306_to_e534_residue e311_to_e525_entry e318_to_i23_rows e360_to_e496_extra e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow
 e407_to_e490_ten e415_to_e415_join e445_to_i49_final e450_to_xw2_fold e488_to_e607_rise e494_to_h10_route e495_to_e498_short e540_to_e559_prefix e53_to_e231_rear e556_to_i44_tape e56_to_e84_odd
 e573_to_e601_four e595_to_e595_mass e59_to_f07_parent e623_to_w03_size e724_to_xv5_poly e726_to_xu2_inst e74_to_e91_irr e74_to_e96_ind
 e764_to_ya6_gone e83_to_e105_model e89_to_e493_accept e9_to_e16_pi ex1_to_ya1_cond ex4_to_xp0_read ex6_to_ex6_row ex6_to_ex6_wave
 exv_to_exv_law exv_to_zg_exit f57_to_xw7_clock h17_to_x17_mark h42_to_xg2_three xe2_to_xy4_adic.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation profile := lin3e584_row.profile.

Module lin3x06_young.
Import lin3e224_rear lin3e226_train lin3r_rules lin3e197_span lin3e216_room lin3e221_loop lin3e226_exit lin3e226_space lin3e227_start lin3e231_rear lin3b2_rle
 lin3e25_body lin3e93_sweep lin3e494_front lin3e225_contact lin3e360_open lin3e223_place.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem line_start n b y r u x :
 let ka:=level n in
 let left:=highLeft (from_index (S n) 25) (stripe ka 23 4) (bigToken u x) in
 5<=ka -> carryData ka 17 2 u x ->
 (p4 (exitSize n)<=Z.of_nat y)%Z -> lin3e25_body.Fin r ->
 exists Rt dst, tailAt n b r=den Rt 0inf /\ stackExit n left y b r -[tm]->+ dst /\
 lin3h07_young.freeAtT n Rt 0 (zStart ka y) dst.
Proof.
 intros ka left K5 C Y R.
 assert (G:3<=y).
 { pose proof (compare_p4 1 (exitSize n) ltac:(unfold lin3e226_space.exitSize,trainExit;lia)) as P.
   change (4<=p4 (exitSize n))%Z in P. lia. }
 destruct (lin3e231_rear.saved_exact n y b r R) as (Rt & Tl & Z0).
 destruct (lin3e607_rise.first_stripe true n y (lin3e197_span.behind (exitSize n) b r)
   Rt u x K5 C G Z0) as (dst & Run & End).
 exists Rt,dst. exact (conj Tl (conj Run End)).
Qed.
End lin3x06_young.

Module lin3ex6u_c_x06_open.
Import Individual62 lin3r_rules lin3e216_room lin3e36_res lin3e218_space lin3e218_return lin3e221_loop lin3e225_path lin3e226_space lin3e227_start
 lin3e25_body lin3e532_budget lin3e93_sweep lin3h03_start lin3i26_open.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem opened n g res r src :
 let ka:=S (S n)+2 in let e:=exitSize n in
 5<=ka ->
 lin3e25_body.Fin r -> irr_started n g r src ->
 exitSize n<=res -> lin3e218_space.ample res g ->
 exists c y b, src -[tm]->+ c /\
 (p4 e<=Z.of_nat y<=16*p4 e)%Z /\
 (Z.of_nat b<=Z.of_nat g+5*Z.of_nat (childP n))%Z /\ lin3e532_budget.creditAt res e b /\
 lin3h09_side.irrFar n true e b r 0 (zStart (level n) y) c.
Proof.
 intros ka e K5 Rf Start Le Am.
 pose proof (compare_p4 _ _ Le) as Power.
 assert (Big:lin3e218_space.ample (exitSize n) g) by (unfold lin3e218_space.ample in *;lia).
 destruct (open_to_exit n g r src K5 Big Start)
   as (y & b & u & v & (Yb & (Low & Ub)) & C2 & Go).
 assert (Cr:creditAt res e b).
 { pose proof (Z.pow_nonneg 4 (Z.of_nat (e+3)) ltac:(lia)).
   assert (P:(0<=p4 res)%Z) by (rewrite p4_eq;apply Z.pow_nonneg;lia).
   fold e in Low,Power. unfold creditAt,lin3e203_ret.power. unfold lin3e218_space.ample in Am. lia. }
 destruct (lin3x06_young.line_start n b y r u v K5 C2 (proj1 Yb) Rf)
   as (Rt & dst & T & Run & Relay).
 exists dst,y,b. split;[exact (progress_trans _ _ _ _ Go Run)|]; split;[exact Yb|]; split;[exact Ub|];
   split;[exact Cr|]; split;[exact Rf|]; exists Rt; exact (conj T Relay).
Qed.
End lin3ex6u_c_x06_open.

Module lin3i41_tenc.
Import lin3e83_law Znumtheory Zpow_facts lin3r_rules lin3f07_parent lin3e221_loop lin3e532_budget lin3e93_sweep lin3e92_crossz lin3e226_space lin3e39_inst
 lin3e20_zone lin3e223_place lin3e41_fin lin3h32_rows lin3e588_cost lin3i25_sizes lin3i25_band
 lin3e41_tow lin3e521_scale lin3e631_shape lin3e636_base lin3i28_link lin3xw3_top.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Section Rows.
Variable n : nat.
Local Notation ka := (level n).
Local Notation C := (Pnx (lin3e223_place.upperP ka)).
Theorem ten_closedF res fc y (mid:Q*tape) v r0 X kd hd bb st :
 let M:=(ka-5)%nat in let f:=farX (exitSize n) C (ka-4) in let e1:=(2+v+f)%nat in
 (5<=ka)%nat ->
 creditAt res (exitSize n) fc -> irrBand n res -> (Z.of_nat fc<p4 (f-3))%Z -> lin3e249_guard.scales5 f v ->
 lin3e714_reserve.margin r0 X kd hd (S v) bb st -> lin3f83_class.kinds8 kd hd ->
 (2*rowP C (S M)+9<=e1)%nat -> (e1+5<=rowP C (S (S M)))%nat ->
 (p4 (exitSize n)<=Z.of_nat y<=16*p4 (exitSize n))%Z ->
 lin3h09_side.irrFar n true (exitSize n) fc (lin3f07_parent.endTail st) 0 (lin3e227_start.zStart ka y) mid ->
 exists dst, mid -[tm]->+ dst /\ lin3i41_tenf.irrTenF n M kd e1 dst.
Proof.
 intros M f e1 K Cr Band Top K5 Mg Kn He1 He2 Y Far.
 assert (EM:(ka-4=S M)%nat) by (unfold M;lia).
 unfold irrBand in Band. unfold e1,f in *. rewrite EM in Band,Top,K5,He1,He2 |- *.
 assert (HP:(M+5<=5*lin3e35_kap.P0K ka)%nat).
 { pose proof (lin3e92_crossz.pK_big ka ltac:(lia)) as B. unfold lin3e83_law.pK in B. lia. }
 set (D:=rD ka).
 set (H:=farX (exitSize n) C).
 assert (Width:forall i,dP (D i)=rowP C i) by exact (row_width ka).
 assert (Height:dbHeight (dP (rD ka M)) (H M)=farE (exitSize n) C (S M)).
 { rewrite Width. reflexivity. }
 destruct (opening_seed n K y Y) as (u & Seed & Plan).
 assert (P:H 0%nat=(exitSize n+lin3e230_fire.third ka+3)%nat).
 { destruct (farE_balance (exitSize n) C 0 (Nat.le_trans 2 10 _ ltac:(lia) (exit_ten n))) as (_ & _ & Size & _).
   unfold H. rewrite Size. change (lin3e230_fire.third ka) with (S C).
   change (farE (exitSize n) C 0) with (exitSize n). change (rowP C 0) with C. lia. }
 rewrite <-P in Plan.
 pose proof (lin3h61_kind.return_bounds kd (2+v+H (S M))) as Bounds.
 assert (E8:(8<=rowP C (S M))%nat) by (change (8<=Pnx (rowP C M))%nat;unfold Pnx;lia).
 change (rowP C (S (S M))) with (Pnx (rowP C (S M))) in He2.
 fold H in He1,He2.
 set (tail:=lin3f07_parent.endTail st) in *.
 unshelve refine (let Done:=lin3e623_top.from_root true n
    H M ltac:(lia) _ (returnKind kd) (returnWidth kd (2+v+H (S M)))
    _ (charged n res fc tail) true (exitSize n) (lin3e227_start.zStart ka y) mid u
    _ _ Seed Plan (ex_intro _ fc (conj (le_n _) (conj Cr Far))) in _).
 - intros i I. rewrite Width. split;[reflexivity|].
   exists (H i-1)%nat. split;[reflexivity|]. split;[exact (proj1 (level_rows n i ltac:(lia)))|discriminate].
 - rewrite Width. lia.
 - rewrite Width. apply lin3h61_kind.guard_return;[lia|lia|unfold Pnx at 1;lia].
 - intro Room. split.
   + rewrite Height. exact (charged_step n tail fc res _ _ Room Band).
   + rewrite Height,Width. exact (charged_pay n M _ fc res v r0 X kd hd bb st HP Room Band K5 Top Mg Kn He1 He2).
 - destruct Done as (T & dst & w & (rho & _ & Suffix) & Run & End).
   exists dst. split;[exact Run|]. exists rho,T,w. rewrite Width in Suffix.
   exact (conj Suffix End).
Qed.
End Rows.
End lin3i41_tenc.

Module lin3x06_line.
Import Znumtheory Zpow_facts lin3r_rules lin3f07_parent lin3e203_parent lin3e221_loop lin3e218_return lin3e532_budget lin3e226_space lin3e201_apply
 lin3h12_join lin3e20_zone lin3e223_place lin3e41_fin lin3i25_sizes lin3i25_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation exitSize := lin3e226_space.exitSize.
Theorem start_line n Pr res dst0 :
 let ka:=level n in let e:=exitSize n in
 Nat.even n=false -> e<=res ->
 lin3f85_top.endStateM n Pr res dst0 ->
 exists kd hd y0 st r X b0 c y b, Pr kd hd y0 /\
  lin3e714_reserve.margin r X kd hd y0 b0 st /\
  (Z.of_nat b<lin3e93_sweep.p4 (y0+12))%Z /\
  dst0 -[tm]->+ c /\ (lin3e93_sweep.p4 e<=Z.of_nat y<=16*lin3e93_sweep.p4 e)%Z /\
  creditAt res e b /\
  lin3h09_side.irrFar n true e b (lin3f07_parent.endTail st) 0 (lin3e227_start.zStart ka y) c.
Proof.
 intros ka e Odd Le End.
 assert (Op:5<=ka) by (unfold ka,level;destruct n;[discriminate|lia]).
 destruct End as (G & gd & st & r & X & kd & hd & y0 & b0 & Eg & -> & F & Am & R & Hg & Mg & HP).
 pose proof (proj1 (lin3e201_apply.sizes n)) as T20.
 assert (Sz:lin3e203_parent.sizeV (lin3e201_apply.t0 n)<=res).
 { pose proof (proj2 (proj2 (lin3e226_space.exit_scale n))) as D. unfold lin3e218_return.depth in D. lia. }
 destruct (lin3h12_join.ample_room (lin3e201_apply.t0 n) res G T20 Sz Am) as (Need & Room).
 pose proof (lin3h03_start.irr_start n gd G (lin3f07_parent.endTail st) Odd Eg Need Room) as Start.
 destruct (lin3ex6u_c_x06_open.opened n G res _ _ Op F Start Le Am)
   as (c & y & b & R1 & Yb & Ub & Cr & Far).
 exists kd,hd,y0,st,r,X. exists b0,c,y,b. split;[exact HP|]. split;[exact Mg|].
 split;[|exact (conj R1 (conj Yb (conj Cr Far)))].
 pose proof (proj1 (proj2 (proj2 (lin3e226_space.exit_scale n)))) as D.
 fold e in D. unfold lin3e225_path.childP in Ub.
 pose proof (Z.pow_gt_lin_r 4 (Z.of_nat y0) ltac:(lia) ltac:(lia)) as P.
 rewrite <-lin3e93_sweep.p4_eq in P.
 replace (y0+12) with (S (S (S (y0+9)))) by lia.
 rewrite !lin3f77_gap.p4_next. rewrite lin3f81_top.p4_nine in Hg |- *.
 clear -Le D R Hg Ub P. lia.
Qed.
Import lin3v17_lopen.
Definition atTen n := lin3f49_tail.tenth true n (level n-5).
Theorem line_open_ten26 n res dst0 (W Tail:nat->Prop) :
 Nat.even n=false -> (level n=5 \/ 8<=level n) -> irrBand n res ->
 (forall v,W v -> lineTest n Tail v) ->
 lin3f85_top.endStateM n (lineMark W) res dst0 -> atTen n Tail dst0.
Proof.
 intros Odd K Band Tests End.
 set (C:=Pnx (upperP (level n))). set (e:=exitSize n).
 assert (Le:e<=res).
 { pose proof (exit_ten n). pose proof (farE_balance e C (level n-4) ltac:(unfold e;lia)).
   unfold irrBand in Band. fold e C in Band. lia. }
 destruct (start_line n _ res dst0 Odd Le End)
   as (kd & hd & y0 & st & r & X & b0 & c & y & b & (Kn & v & -> & HW) & Mg & Ub & R1 & Yb & Cr & Far).
 destruct (Tests v HW) as (V & Size & He1 & He2 & Window).
 fold e C in Size. set (f:=farX e C (level n-4)) in *.
 pose proof (lin3e249_size.last_separation f v V ltac:(lia)) as K5.
 pose proof (Z.lt_le_trans _ _ _ Ub (lin3f81_top.p4_mono (S v+12) (f-3) ltac:(lia))) as CapB.
 destruct (lin3i41_tenc.ten_closedF n res b y c v r X kd hd b0 st ltac:(lia) Cr Band CapB K5 Mg Kn He1 He2 Yb Far)
   as (dst & Run2 & rho & R & w & Suf & Stack & Hold).
 exists dst,R,w. split;[exact (progress_trans _ _ _ _ R1 Run2)|]. split;[exact Stack|]. split;[exact Hold|].
 set (T:=rowP C (S (level n-5))).
 destruct (lin3v20_mid.far_window kd (2+v+f) (Pnx T) rho ltac:(clear;lia)) as (Kind & Width).
 do 2 eexists. split;[exact Kind|]. split;[exact Suf|exact (Window _ Width)].
Qed.
End lin3x06_line.
