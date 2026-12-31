From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import b2_to_s3_walk d18_to_d26_hand d25_to_e24_law_p1 d27_to_d36_late e59_to_f07_parent e478_to_e478_gen e52_to_e52_e2
 e134_to_i06_rear e111_conv_to_int e112_to_e216_room e210_to_e690_price e93_to_e191_boundary e126_to_e402_gate e121_to_e202_path e201_to_e203_parent
 e21_to_e196_balance e136_to_e608_balance e15_to_e17_bval e17_to_e54_endl e22_to_e57_ev e25_to_e67_next e56_to_e84_odd e63_to_e72_lev e74_to_e76_ev
 e74_to_e91_irr e74_to_e96_ind r2_to_r6_sym r_to_t_count c1_to_s8_bor.
From L3 Require lin3e76_gap lin3b1_jump lin3e35_kap e37_to_e127_toti.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Import lin3e111_marg lin3e714_reserve lin3e714_read lin3e136_fs lin3e126_read lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3c3_marker
 lin3d24_leftend lin3d25_train lin3e17_any lin3e22_fam lin3e23_body lin3e23_seq lin3e23_end lin3e25_body lin3e35_kap lin3e49_te lin3d28_dd
 lin3e51_wakef lin3e56_memo lin3e65_const lin3e69_lci lin3e69_seq lin3e72_ind lin3e72_join lin3e74_c0 lin3e74_cyc lin3e76_gap lin3e82_word
 lin3e84_seq lin3e93_sweep lin3e96_ind lin3e112_cls lin3e112_join lin3e121_ind lin3e121_lev lin3e136_gap lin3e136_frz lin3e200_size lin3e24_coord
 lin3e79_room lin3e59_chain lin3d27_death.
Local Open Scope Z_scope.
Definition DeathGap (m:nat) (g:nat) (rr:side) (dst:Q*tape) : Prop :=
 exists gd:nat,lin3e200_size.last_gap m gd /\ dst=DthAt (S m) true gd
   (lin3e51_wakef.fzB (PbS m (S (qE m))) ([S1] *> [S0]^^g *> rr)).
Lemma next_front m : PbS m (S (qE m))=lin3e201_law.front (lin3e201_apply.t0 m).
Proof. unfold lin3e201_law.front,lin3e201_apply.t0. rewrite !lin3e84_seq.lp_S. lia. Qed.
(* A level whose first gap has 1000*16^p blanks more than at a regular start
   passes all its visits but the opening one, and its death leaves the rest. *)
Lemma level_dies n (e:nat) R : let l:=seqL n in let p:=lp l in let ka:=(S n+2)%nat in
 lin3e25_body.Fin R -> 1000*16^Z.of_nat p<=Z.of_nat e ->
 exists gd:nat, Z.of_nat gd=visitFb (S n) l 0+Z.of_nat e-EvEOf p (xqN ka 0)-6*Z.of_nat p-24-tollL (P0K ka) /\
 SA p (map N.to_nat (lTkA l)) (Z.to_nat (lgA l)) (Z.to_nat (lgB l)) 0 (Z.to_N (visitFb (S n) l 0)) ([S0]^^e *> R) -[tm]->+ DthAt n true gd R.
Proof.
 intros l p ka FR HB. pose proof (seq_level n) as HL. fold l in HL. assert (M:(1<=S n)%nat) by lia.
 pose proof (Q_big _ l M HL) as Qb. pose proof (P4_big _ l M HL) as Pb. pose proof (P0K_real _ l M HL) as PK. fold p ka in Qb,Pb,PK.
 destruct (visit_room _ l M HL 0 ltac:(lia)) as (_ & _ & Pos). pose proof (visit_pos _ l M HL 0 ltac:(apply (list_fits _ l M HL);lia)) as VP.
 change (visitV (S n) l 1) with (EvEOf p (xqN ka 0)) in VP.
 pose proof (visit_free _ l M HL 0 ltac:(lia)) as Free. rewrite Free,lin3e23_body.SA_split,lpow_add,Str_app_assoc.
 unfold visitU in Free. change (visitV (S n) l 1) with (EvEOf p (xqN ka 0)) in Free. fold p ka in Free.
 pose proof (KdU_bnd (P0K ka) ltac:(lia)) as KU.
 pose proof (lin3e17_law.LpN_Z (P0K ka)) as LK. replace (Z.of_nat (S (P0K ka))) with (4+2*Z.of_nat p) in LK by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r in LK by lia. change (4^2) with 16 in LK. change (4^4) with 256 in LK.
 destruct (at_death n true R (N.to_nat (lin3e36_res.GK ka 0)+e) FR ltac:(fold ka;clear -HB KU LK Qb Pb PK;lia)) as (gd & Egd & Run).
 exists gd. split;[fold ka in Egd;clear -Egd Free VP Pos;lia|]. rewrite lpow_add,Str_app_assoc in Run. exact Run.
Qed.
Lemma bridge_power m p : S (qE m)=(p+2)%nat -> let x:=4^Z.of_nat p in lin3e93_sweep.p4 (3*qE m+6)=262144*(x*x*x).
Proof.
 intros Q x. rewrite lin3e93_sweep.p4_eq. replace (Z.of_nat (3*qE m+6)) with (Z.of_nat p+Z.of_nat p+Z.of_nat p+9) by lia.
 rewrite !Z.pow_add_r by lia. fold x. change (4^9) with 262144. ring.
Qed.
Theorem start_gap m (g:nat) rr : Nat.even m=false -> lin3e25_body.Fin rr ->
 lin3e93_sweep.p4 (3*qE m+6)<=Z.of_nat g ->
 exists dst h,
 lin3d38_level0.Barr0 (retS (map N.to_nat (pinchK m)) ([S0]^^(N.to_nat (aEBN m)) *>
   train Short (S (qE m)) g rr)) -[tm]->+ dst /\
 Z.of_nat g-lin3e93_sweep.p4 (3*qE m+6)<=Z.of_nat h<=Z.of_nat g /\ DeathGap m h rr dst.
Proof.
 intros Odd Fr Room. set (l:=seqL (S m)). set (q:=S (qE m)). pose proof (seq_level (S m)) as HL. fold l in HL.
 assert (M:(1<=S (S m))%nat) by lia.
 destruct (eb_far m Odd) as (Fb & F3 & F1 & F2 & F4). cbv zeta in F1. fold l in F1. fold l q in F4.
 destruct (facts m) as (Big & Lin & PK & Q). unfold base in Big,Lin. fold l q in Big,Lin,PK,Q.
 destruct (visit_prem _ l M HL 0 ltac:(lia)) as (G6 & ET). rewrite <-(G0_eq _ l M HL) in G6,ET.
 pose proof (EV0_15 _ l M HL) as E15. destruct (EV0_bd _ l M HL) as (E240 & Drop).
 pose proof (lev_pa _ l M HL) as Pa. pose proof (P4_L _ l M HL) as PL. pose proof (x0_val _ l M HL) as X0.
 pose proof (visit_row _ l M HL 0 ltac:(lia)) as N0. rewrite <-(G0_eq _ l M HL) in N0. change (visitX (S (S m)) 0) with (x0N (S (S m)+2)) in ET,N0. destruct (visit_room _ l M HL 0 ltac:(lia)) as (_ & N1Q & _).
 set (p:=lp l) in *. set (E:=EvEOf p (x0N (S (S m)+2))) in *.
 set (R0:=train Short q g rr).
 pose proof (pinch_seq m (aEBN m) Fb (6*Lp (qE m)) (train Short (qE m) g rr) F3
   (Fin_train _ _ _ _ Fr)) as Pinch.
 change (mk6 *> [S0]^^(6*Lp (qE m)) *> train _ _ _ _) with R0 in Pinch.
 fold l p in Pinch.
 (* the register behind its own train *)
 destruct (ordinary_register p (x0N (S (S m)+2)) _ Fb ltac:(clear -Pa;unfold aL in Pa;lia) G6 (lin3e22_stop.xs_even _ 0) ET
   (ls 0inf (map N.to_nat (lTkA l)++KA)) R0) as (w & n & c & Ok & Lw & Cw0 & Vw & Cw & Run1).
 pose proof (e37_to_e127_toti.lin3e38_lvk.p4_lin p ltac:(clear -Pa;unfold aL in Pa;lia)) as P100.
 specialize (Run1 ltac:(clear -F1 Cw0 P100 Big;lia)). rewrite (regET_phi (2*p+4) w Ok Lw) in Run1.
 set (I:=E-Z.of_N Fb+4) in *. set (x:=4^Z.of_nat p) in *.
 assert (Eq:p4 q=16*x) by (unfold x;rewrite p4_eq,Q,Nat2Z.inj_add,Z.pow_add_r by (clear;lia);apply Z.mul_comm).
 rewrite (lin3e69_size.pow4_sq p) in F4,E240,E15. fold x in F4,E240,E15. rewrite <-(p4_eq q),Eq in F4.
 assert (X2:1000000*x<=x*x) by (apply Z.mul_le_mono_nonneg_r;clear -Big;lia).
 assert (XA:0<=138*(x*aL (S (S m)))<=x*x).
 { replace (138*(x*aL (S (S m)))) with (x*(138*aL (S (S m)))) by ring.
   split;[apply Z.mul_nonneg_nonneg|apply Z.mul_le_mono_nonneg_l];clear -Pa Lin Big;unfold aL in *;lia. }
 assert (IB:16*x+x*x<=I<=274*(x*x)) by (unfold I;clear -F1 F4 E15 XA X2;lia).
 assert (Eu:p4 (S (2*p+4))=1024*(x*x)).
 { replace (S (2*p+4)) with (p+p+5)%nat by (clear;lia). rewrite !p4plus,(p4_eq p). fold x. change (p4 5) with 1024. ring. }
 (* the train, its short end and the blanks behind it *)
 assert (H1:lin3e213_contact.holding (KE,[],(2*p+4)%nat,I) (n+lin3e107_cfold.cl KE [] w+N.to_nat (Fb-c)) (ls 0inf (map N.to_nat (lTkA l)++KA)) R0
   (cfgS (KE,[],(2*p+4)%nat,I) w (ls 0inf (map N.to_nat (lTkA l)++KA)) n ([S0]^^(N.to_nat (Fb-c)) *> R0))).
 { exists w,(Fb-c)%N,n. split;[|exact (conj eq_refl eq_refl)].
   split;[intro Z0;rewrite Z0 in Lw;cbn in Lw;clear -Lw;lia|]. split;[exact Lw|]. split;[reflexivity|].
   unfold Eh,I. cbn [hv]. fold E in Vw. clear -Vw Cw0 F1 P100 Big;lia. }
 (* Its value is at least 1/512 of the range, so a margin with ratio 300 holds. It is in the lower half, and stays there. *)
 set (z:=(2*p+6+q)%nat). assert (Uz:z=(2*p+6+q)%nat) by reflexivity.
 assert (Eq2:p4 (S p)=4*x) by (unfold x;rewrite <-p4_eq;apply fourS). assert (Ez:p4 z=65536*(x*x*x)).
 { replace z with (p+p+p+8)%nat by (unfold z;clear -Q;lia). rewrite !p4plus,(p4_eq p). fold x. change (p4 8) with 65536. ring. }
 assert (Mgn:margin 300 (p4 (S p)) KE 0 (2*p+4) (bres I) (KE,[],(2*p+4)%nat,I)).
 { split;[repeat split;left;exact (conj (lin3e105_skel.bres_lt I) eq_refl)|]. exists (x*x). rewrite fourS in Eu.
   unfold lin3e111_marg.zl,lin3e111_marg.Mg,lin3xs6_rel.dn,lin3xs6_rel.nu,lin3xs6_rel.keep. cbn [isV]. rewrite Eq2.
   clear -Eu IB X2 Big. split;[left|];lia. }
 assert (Cb:BQ (2*p+4+q)<=256*x) by (unfold BQ,passesZ;clear -P100 Pa Lin Big Q;unfold aL in Pa;lia).
 pose proof (bridge_power m p Q) as C. cbv zeta in C. fold x in C. rewrite C in Room.
 assert (X3:1000000*(x*x)<=x*x*x) by (apply Z.mul_le_mono_nonneg_l with (p:=x*x) in Big;[clear -Big;lia|clear -X2 Big;lia]).
 destruct (lin3e366_drop.train_return 300 (S p) KE 0 (2*p+4) _ _ q Short K1 z _ 0inf (map N.to_nat (lTkA l)++KA) g rr _ ltac:(clear;lia) ltac:(rewrite Eq2;clear -Big;lia) ltac:(discriminate) ltac:(clear -Q;lia)
  ltac:(rewrite Eq;unfold BQ,passesZ;clear -P100 Pa Lin Big;unfold aL in Pa;lia) ltac:(rewrite Eq2;clear -Cb Big;lia) Mgn ltac:(cbn [lower];rewrite fourS in Eu;clear -Eu IB X2 Big;lia)
  ltac:(intro;replace z with (2+(2*p+4+q))%nat by (unfold z;clear;lia);reflexivity) ltac:(rewrite Ez;clear -Room Cb X3 X2 Big;lia) H1) as (V & y & h & (Vl & Vu & V4) & Run3 & Rest & Count).
 rewrite Ez in Vl,Vu. assert (VB:2000*(x*x)<=V /\ V+2000*(x*x)<=140000*(x*x*x)) by (clear -Vl Vu Cb X3 X2 Big;lia).
 destruct VB as (VL & VU). pose proof (lin3s9_fresh.cellsW_le (blk z (Lp z-1))) as CB. rewrite blk_len in CB.
 assert (H:Z.of_nat g-p4 (3*qE m+6)<=Z.of_nat h<=Z.of_nat g) by (rewrite C,Rest;cbn [endNeed];unfold cwx;clear -CB VL VU X2 X3 Lin Q Big Uz;lia).
 cbn [endCfg freeze_tape isV kT] in Run3. set (N1:=S y) in *. clearbody N1.
 replace (z-1)%nat with (2*p+5+q)%nat in Run3 by (unfold z;clear;lia).
 (* what it read more than at a regular start enters the first gap *)
 pose proof (lin3e213_train.mass_formula q) as Mass. rewrite Eq in Mass.
 rewrite (cl_P KE) in Count by (discriminate || reflexivity). cbn [hc kT tc tlen length tofs endGap freeze_count isV] in Count. change (length (cells Short)) with 14%nat in Count.
 destruct (toll_mod4 (P0K (S (S m)+2))) as (o & U4).
 set (n0:=visitN (S (S m)) l 0) in *. set (e:=(N1-S (Z.to_nat n0))%nat).
 assert (Val:Z.of_nat N1-n0-1=V-E+Z.of_N Fb+Z.of_nat (lin3e213_train.trainMass q)-4*Z.of_nat p-7).
 { unfold aOf in N0. fold E in N0. assert (Le:(c<=Fb)%N) by (clear -F1 Cw0 P100 Big;lia). clear -Count Lw Cw Vw Q F1 Uz N0 Le. clearbody q E n0. lia. }
 assert (Lo:1000*(x*x)<=Z.of_nat N1-n0-1) by (clear -Val VL E15 XA F1 F4 X2 Big Mass Q;lia).
 assert (Ee:Z.of_nat e=Z.of_nat N1-n0-1) by (unfold e;clear -Lo N1Q Big X2;lia). rewrite <-Ee in Val,Lo.
 set (Z:=fzB _ _) in Run3.
 assert (FZ:lin3e25_body.Fin Z) by apply Fin_fzB,(lin3e25_body.Fin_app [S1]),lin3e25_body.Fin_pow,Fr.
 assert (Run4:Start p (map N.to_nat (lTkA l)) (Z.to_N (G0Z p (S (S m)+2))) Fb R0 -[tm]->+
   SA p (map N.to_nat (lTkA l)) (Z.to_nat (lgA l)) (Z.to_nat (lgB l)) 0 (Z.to_N (visitFb (S (S m)) l 0)) ([S0]^^e *> Z)).
 { apply (start_extra _ l M HL (seq_runs (S m)) Fb R0 Z e FZ). fold n0.
   replace (S (Z.to_nat n0+e)) with N1 by (clear -Ee N1Q X2 Big;lia).
   eapply evstep_progress_trans;[exact Run1|]. rewrite <-(cfgK_P KE) by discriminate.
   exact Run3. }
 (* and the level runs to its death *)
 destruct (level_dies (S m) e Z FZ ltac:(rewrite (lin3e69_size.pow4_sq (lp (seqL (S m))));exact Lo)) as (gd & Egd & Run5).
 eexists. exists h. split;[exact (progress_trans _ _ _ _ Pinch (progress_trans _ _ _ _ Run4 Run5))|].
 split;[exact H|]. exists gd. split;[|reflexivity].
 unfold last_gap,base. fold l p x. unfold visitFb,visitV in Egd. change (visitX (S (S m)) 0) with (x0N (S (S m)+2)) in Egd. fold l p E in Egd.
 assert (V1:Z.of_nat gd=V-E-24*LN_ p+3*Z.of_N (x0N (S (S m)+2))-320*aL (S (S m))+Z.of_N Fb+Z.of_nat (lin3e213_train.trainMass q)-10*Z.of_nat p-139
   -EvEOf p (xqN (S (S m)+2) 0)+E-tollL (P0K (S (S m)+2))) by (clear -Egd Val;lia).
 rewrite V1. split.
 + clear -E15 Drop Pa X0 Q F2 Mass U4 V4. lia.
 + pose proof (toll_nonneg (P0K (S (S m)+2))) as U0.
   clear -E15 Drop Pa X0 F4 Mass Q Lin VU X2 XA PL U0 Big. lia.
Qed.
