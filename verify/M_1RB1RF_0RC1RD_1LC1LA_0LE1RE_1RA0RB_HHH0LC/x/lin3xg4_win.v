(* lin3xg4_win (written by work/lin3xg4/gen_num.py): lin3x13_win.merge_win_gen with the upper edge 8366/1000 for 835/100; the true edge of mergeWin is 251/30 = 8.36667 *)
From L3 Require lin3e20_zone lin3e28_crit lin3e28_merge lin3e38_lvk lin3e38_win lin3h15_e504_class lin3h70_root lin3x10_contact lin3x10_good lin3x10_mergeroot lin3x10_num lin3x13_win lin3x13_words.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e9_unit lin3e35_kap lin3e35_hcr lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e41_tow lin3e223_place lin3e227_upper lin3e257_measured lin3e259_index lin3e309_factors lin3h15_base lin3h68_root lin3b1_jump lin3s7_blk lin3e15_ucls lin3e15_inst lin3e221_loop lin3e678_scale lin3e678_range lin3e108_end lin3e15_cross lin3e9_inv lin3e716_rear.
Local Open Scope Z_scope.
Local Opaque Z.pow.
Lemma four_big n : (9<=n)%nat -> 10000*Z.of_nat n<=4^Z.of_nat n.
Proof.
 intro H. pose proof (lin3e38_lvk.p4_lin (n-4) ltac:(lia)) as A. replace (Z.of_nat n) with (Z.of_nat (n-4)+4) by lia. rewrite Z.pow_add_r by lia. change (4^4) with 256.
 revert A. generalize (4^Z.of_nat (n-4)). assert (Z:5<=Z.of_nat (n-4)) by lia. revert Z. generalize (Z.of_nat (n-4)). clear. intros. lia.
Qed.
Lemma fall_wide ka x : let P:=upperP ka in let K:=(P-1)%nat in (7<=ka)%nat -> 33*4^Z.of_nat P<=4*x -> 1000*x<=8366*4^Z.of_nat P -> fall (lowD ka 3) x=K.
Proof.
 intros P K K7 A B. pose proof (lin3x13_win.k3 ka K7) as k3. destruct (lin3x13_win.P_ok ka K7) as [E Bg]. fold P in E,Bg. fold K in E. unfold fall. change (dP (lowD ka 3)) with P. change (dcl (lowD ka 3)) with ucfz.
 assert (Hu:0<=Z.of_N (ub ucfz)<=3 /\ 0<=uD ucfz<=1000) by (vm_compute;repeat split;discriminate).
 apply scale_at. unfold startBand. rewrite UKg_C. pose proof (UK_R P (regPL ka 1 k3)) as T. rewrite T.
 pose proof (pow4_L K) as G. rewrite Nat2Z.inj_succ,Z.pow_succ_r in G by lia.
 pose proof (lin3x13_win.four_K ka K7) as F4. fold P in F4. fold K in F4. rewrite F4 in A,B. pose proof (lin3e38_lvk.p4_lin K ltac:(lia)) as Pl.
 rewrite E,lin3s7_blk.LpN_S. destruct Hu as [Ub U]. clear - A B Ub U G Pl Bg E.
 revert A B Ub U G Pl. generalize (4^Z.of_nat K),(ub ucfz),(uD ucfz),(LpN K). assert (975<=K)%nat by lia. clear - H. intros. lia.
Qed.
Theorem merge_win_wide n C : (7<=level n)%nat -> lin3h68_root.firstOverL true (level n) C ->
 33*root_power (level n)<=4*lin3x10_mergeroot.priceAt n C -> 1000*lin3x10_mergeroot.priceAt n C<=8366*root_power (level n) ->
 lin3x10_good.mergeWin n C.
Proof.
 intros K7 F A B. pose proof (lin3x13_win.price_class n C K7 F) as Cx. revert Cx A B. unfold lin3x10_good.mergeWin. cbv zeta.
 generalize (lin3x10_mergeroot.priceAt n C). revert K7. generalize (level n). clear. intros ka K7 x Cx A B. unfold root_power in A,B.
 pose proof (fall_wide ka x K7 A B) as Fa. pose proof (lin3x13_win.four_K ka K7) as F4. destruct (lin3x13_win.P_ok ka K7) as [E Bg].
 destruct (lin3x13_win.P_four ka K7) as (a & Pa).
 pose proof (lin3x13_win.window_D ka K7 x Cx) as WD. pose proof (lin3x13_win.window_T ka K7 x Cx) as WT.
 rewrite (lin3x13_win.offset_closed ka K7 x) in WD. match goal with |- context [(AP ?k-?r)%Z] => replace (AP k-r)%Z with (136*4^Z.of_nat (upperP ka-1)-4*x-12*Z.of_nat (upperP ka-1)-28)%Z by (symmetry;exact (lin3x13_win.land_closed ka K7 x)) end.
 rewrite (lin3x13_win.offset_closed ka K7 x),(lin3x13_win.rest_closed ka K7 x).
 set (P:=upperP ka) in *. set (K:=(P-1)%nat) in *.
 pose proof (four_big K ltac:(clear - Bg E;lia)) as Pl.
 assert (F5:4^Z.of_nat (S K)=4*4^Z.of_nat K) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by (clear;lia);reflexivity).
 rewrite F4 in A,B. rewrite F5.
 assert (KP:Z.of_nat K=4*a-1) by (clear - Pa E;lia).
 assert (X4:exists c,4^Z.of_nat K=4*c).
 { exists (4^Z.of_nat (K-1)). rewrite <-Z.pow_succ_r by (clear;lia). f_equal. clear - E Bg. lia. }
 assert (Kb:975<=Z.of_nat K) by (clear - E Bg;lia).
 destruct (lin3x13_win.size_room ka K7) as [Sr _]. change (3*ka+18<=K)%nat in Sr.
 split;[exact Fa|]. clear Fa.
 assert (Pos:0<=136*4^Z.of_nat K-4*x-12*Z.of_nat K-28) by (revert A B Pl Kb;generalize (4^Z.of_nat K),(Z.of_nat K);clear;intros;lia).
 split;[revert A B Pl Kb;generalize (4^Z.of_nat K),(Z.of_nat K);clear;intros;lia|].
 split;[revert A B Pl Kb;generalize (4^Z.of_nat K),(Z.of_nat K);clear;intros;lia|].
 split;[exists false,(ka+5)%nat,(ka+6)%nat;exact WD|].
 destruct X4 as (c & X4).
 split.
 { rewrite X4,KP. replace (4*x+9*(4*a-1)+19-128*(4*c)) with (2+(x+9*a+2-128*c)*4) by ring. rewrite Z_mod_plus_full. reflexivity. }
 split;[split;[exact Pos|revert A B Pl Kb;generalize (4^Z.of_nat K),(Z.of_nat K);clear;intros;lia]|].
 split.
 { rewrite X4,KP. replace (136*(4*c)-4*x-12*(4*a-1)-28) with ((136*c-x-12*a-4)*4) by ring. apply Z_mod_mult. }
 exists (ka+6)%nat. split;[clear - Sr;lia|exact (WT Pos)].
Qed.
