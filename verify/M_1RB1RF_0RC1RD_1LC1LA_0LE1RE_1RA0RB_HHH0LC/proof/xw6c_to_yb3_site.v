(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 d0_to_e12_ret e105_to_e107_skel e105_to_e707_train e115_to_e362_gate e126_to_e402_gate e12_to_e17_bval
 e17_to_f74_low e184_to_e227_upper e19_to_e21_chk e20_to_ex5_tie e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry e227_to_e335_child
 e227_to_e610_mature e252_to_e391_range e259_to_i38_budget e26_to_e485_digits e27_to_xv8_fall e308_factor_to_test e30_to_e40_chk e33_to_e115_p10
 e36_to_e78_old e38_to_e772_index e39_to_w08_pow e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e499_to_e512_hit e610_to_h07_all
 e650_to_xv4_visit e708_to_e709_stage e708_to_x04_series e74_to_e196_spill e774_to_xf2_cut e775_to_xu2_fall e79_to_e455_front e83_to_e89_tokj
 e84_to_zq_form e89_to_e701_range e92_to_e509_factor e94_to_e134_era f11_to_f80_f12_child f14_to_v04_gain f15_to_w59_price f17_to_h93_rows
 h92_to_x75_band h94_to_x28_fser m1_to_m2_reent v04_band_to_bsite v07_to_xb8_zeron v08_to_xs8_ladmarg v16_to_xt6_lser v20_to_xm9_room v20_to_xt6_lnum
 w45_to_w59_tail xd0_to_zg_restnum xd9_to_xv3_route xe0_to_xw6b_land xi2_to_xt2_prod xu9_to_xw6_site xu9_to_ya5_route xv3_to_ya5_walk.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3xw6c_band.
(* The numbers of the cascade for every R > 75/16.  X = 4^PK = 16 a^4, a = 2^pK, A = the merge's deficit two indices on, Y = its measured price.
   high_window_all: 75 Y < 16 a (R > 75/16) and a <= 5 Y (R <= 5) give 32 X + 64 PK + 1000 <= A, 2 A <= 69 X and a strip j = S i0 of lin3xu2_core.onStrip with j <= P0K.
   Reason: 75 Y <= 16 a - 1 (integers) gives 512 X - 15 A >= 100 a^3, and strip j ends at 512 X - 40 X / 4^j, so j <= P0K (4^P0K = a^2) is always enough. *)
Import lin3e35_kap lin3e83_law lin3e92_inv lin3e134_tok lin3e772_index lin3e774_residue lin3xu2_seed lin3xu2_core.
Local Open Scope Z_scope.
Lemma all_alg a u z A P : 1024<=a -> 0<=u<=a -> 0<=z -> 0<=P -> 64*P+400<=a*a*a ->
 3*A=7680*(a*a*a*(5*z+2))+384*(a*a*(5*z+2))-16*(a*(5*z+2))-96*a-256*u-4*z-60 ->
 75*(5*z+2)<=16*a-1 -> a+1<=5*(5*z+2) ->
 100*(a*a*a)<=512*(16*(a*a*a*a))-15*A /\ 32*(16*(a*a*a*a))+64*P+1000<=A.
Proof.
 intros Ha Hu Hz HP0 HP HA Lo Hi. set (Y:=5*z+2) in *.
 assert (P2:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (P3:1024*(a*a)<=a*a*a) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia).
 assert (H1:a*a*a*(75*Y)<=a*a*a*(16*a-1)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact Lo]).
 assert (H2:a*a*(75*Y)<=a*a*(16*a-1)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact Lo]).
 assert (H3:a*a*a*(a+1)<=a*a*a*(5*Y)) by (apply Z.mul_le_mono_nonneg_l;[lia|exact Hi]).
 assert (H4:1024*(a*Y)<=a*a*Y) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;[unfold Y;lia|exact P2]).
 assert (H5:0<=a*Y) by (apply Z.mul_nonneg_nonneg;unfold Y;lia).
 assert (H6:1024*(a*a*a)<=a*a*a*a) by (rewrite (Z.mul_comm (a*a*a) a);apply Z.mul_le_mono_nonneg_r;lia).
 replace (a*a*a*(75*Y)) with (75*(a*a*a*Y)) in H1 by ring. replace (a*a*a*(16*a-1)) with (16*(a*a*a*a)-a*a*a) in H1 by ring.
 replace (a*a*(75*Y)) with (75*(a*a*Y)) in H2 by ring. replace (a*a*(16*a-1)) with (16*(a*a*a)-a*a) in H2 by ring.
 replace (a*a*a*(a+1)) with (a*a*a*a+a*a*a) in H3 by ring. replace (a*a*a*(5*Y)) with (5*(a*a*a*Y)) in H3 by ring.
 assert (Zy:z<=Y /\ 1<=Y) by (unfold Y;lia).
 set (q3:=a*a*a*Y) in *. set (q2:=a*a*Y) in *. set (q1:=a*Y) in *. set (d4:=a*a*a*a) in *. set (d3:=a*a*a) in *. set (d2:=a*a) in *. clearbody q3 q2 q1 d4 d3 d2 Y. split;lia.
Qed.
(* the least strip *)
Lemma strip_find P x J : (S J<=P)%nat -> (512*scale 0-40)*scale P<15*chargeAt P x*scale 0 ->
 15*chargeAt P x*scale J<=(512*scale J-40)*scale P -> exists i0,(S i0<=J)%nat /\ onStrip P (S i0) x.
Proof.
 induction J as [|J IH];intros HJ L0 H;[exfalso;lia|].
 destruct (Z_le_gt_dec (15*chargeAt P x*scale J) ((512*scale J-40)*scale P)) as [A|A].
 - destruct (IH ltac:(lia) L0 A) as (i0 & I & S). exists i0. split;[lia|exact S].
 - exists J. split;[lia|]. apply strip_edges;[lia|]. split;[|exact H]. rewrite scaleS.
   replace ((512*(4*scale J)-160)*scale P) with (4*((512*scale J-40)*scale P)) by ring. replace (15*chargeAt P x*(4*scale J)) with (4*(15*chargeAt P x*scale J)) by ring. lia.
Qed.
Theorem high_window_all k i j : let P:=PK k in let x:=remT k i j in (3<=k)%nat -> (2<=j)%nat -> expOK i j ->
 75*Yq k i j<16*2^pK k -> 2^pK k<=5*Yq k i j ->
 32*scale P+64*Z.of_nat P+1000<=chargeAt P x /\ 2*chargeAt P x<=69*scale P /\ exists i0,(S i0<=P0K k)%nat /\ onStrip P (S i0) x.
Proof.
 intros P x K J E Lo Hi.
 destruct (lin3v04_band.deficit_Y k i j K J E) as (z & U & Z0 & H3 & H4). rewrite U in Lo,Hi.
 pose proof (lin3xu9_band.pow_not_five (pK k) (5*z+2) ltac:(unfold pK;lia)) as Ne.
 pose proof (proj1 (A_big k K)) as B.
 assert (Pb:64*Z.of_nat P+400<=2^pK k*2^pK k*2^pK k).
 { assert (Ep:Z.of_nat P=2*pK k+2) by (unfold P,PK,pK;lia).
   pose proof (Z.pow_gt_lin_r 2 (pK k) ltac:(lia) ltac:(unfold pK;lia)) as G. rewrite Ep. set (a:=2^pK k) in *.
   assert (H1:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;(clear - B Hi Ne a;lia)). assert (H2:1024*a*a<=a*a*a) by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 pose proof (all_alg _ _ z _ (Z.of_nat P) B (u_le k K) Z0 (Nat2Z.is_nonneg _) Pb H3 ltac:(lia) ltac:(lia)) as (Q1 & Q2).
 pose proof H4 as Xe. rewrite <-H4 in Q1,Q2.
 change (lin3e701_range.deficit k i j) with (chargeAt P x) in Q1,Q2. fold P in Q1,Q2,Xe. change (4^Z.of_nat P) with (scale P) in Q1,Q2,Xe.
 pose proof (scale_pos P) as Xp. set (a:=2^pK k) in *.
 assert (P2:1024*a<=a*a) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (P3:1024*(a*a)<=a*a*a) by (rewrite Z.mul_assoc;apply Z.mul_le_mono_nonneg_r;lia).
 split;[exact Q2|]. split;[lia|].
 assert (S0:scale 0=1) by reflexivity.
 assert (Sa:scale (P0K k)=a*a).
 { unfold scale,a,pK. change 4 with (2^2). rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (clear - Hi Ne a;lia). f_equal. lia. }
 apply strip_find;[unfold P,PK;lia|rewrite S0;lia|]. rewrite Sa.
 assert (Q3:40*scale P<=(512*scale P-15*chargeAt P x)*(a*a)).
 { apply Z.le_trans with (100*(a*a*a)*(a*a));[|apply Z.mul_le_mono_nonneg_r;lia]. rewrite Xe.
   replace (100*(a*a*a)*(a*a)) with (100*a*(a*a*a*a)) by ring. replace (40*(16*(a*a*a*a))) with (640*(a*a*a*a)) by ring. apply Z.mul_le_mono_nonneg_r;(clear - B Hi Ne a;lia). }
 lia.
Qed.
End lin3xw6c_band.

Module lin3xw6c_cross.
(* A crossing that takes the cascade, from the slot to the finished trail, for every 75/16 < R <= 5 (75 Y < 16*2^pK). *)
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3m2_ahalf lin3e13_turn lin3e20_asc lin3e93_sweep lin3h05_origin lin3h07_shift lin3e787_stop
 lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e227_relay lin3h94_tail lin3e137_cnt lin3e326_tokens lin3e35_kap
 lin3e83_law lin3e92_inv lin3e92_crossz lin3e36_res lin3e96_ind lin3e368_origin lin3e37_lean lin3f01_tight lin3e221_place lin3e224_rear lin3e223_cycle
 lin3e35_hcr lin3e21_res lin3e36_deb lin3e36_resK lin3e451_pairs lin3e26_step lin3e30_gen lin3e108_l1s lin3f01_enter lin3xv3_num lin3xu9_two
 lin3xv3_cross.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO lin3xw6c_band.high_window_all.
Theorem cross_tailA o n Fb h0 t w (Rr:list run) c nn :
 let ka:=level n in let a1:=trailIndexO ka o h0 in let h:=S h0 in let a:=trailIndexO ka o h in let i:=i0K ka+(a-2) in
 i0K ka+4<=firstIndex o h0 -> fitsK ka nn -> a1+1<=nn -> 3<=t -> 2*h+4<=cntA (S n) o ->
 valOKh ka (i0K ka+(a1-2)) (t+1) -> valOKh ka i (t+2) -> expOK i (2+t) ->
 (75*Yq ka i (2+t)<16*2^pK ka)%Z -> (2^pK ka<=5*Yq ka i (2+t))%Z -> (capK ka<=tokJ ka i (t+1))%Z -> gapSizeR ka w ->
 slot n o h0 t (Placed w) (Lres (S n) Fb) (den Rr 0inf) c ->
 exists vs g p rest Rt dst,c -[tm]->+ dst /\ 2<=length vs+1 /\ dropsRearR ka vs g p rest Rt Rr /\
  4<=a /\ firstIndex o h=i0K ka+a /\
  tailAtO o n (Lres (S n) Fb) h a t (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka a1 h a i I1 F Fn T3 N V1 V2 Ex2 Band P5 Cap Gs Sl.
 assert (K:3<=ka) by (unfold ka,level;lia).
 assert (Pos:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 destruct (slot_indexO ka o h0 I1) as (A1 & X1 & _). fold a1 in A1,X1.
 assert (Fa:4<=a /\ firstIndex o h=i0K ka+a /\ a1+2=a /\ i0K ka+(a1-2)+2=i).
 { clear - I1 A1 X1. unfold i,a,a1,h,trailIndexO,pairBase,firstIndex in *. lia. }
 destruct Fa as (A4 & X & Ea & Ei).
 destruct (placed_trailO o n h0 t w (Lres (S n) Fb) Rr c nn I1 F ltac:(fold ka a1;lia) ltac:(lia) V1 Sl) as (_ & Start).
 fold ka a1 in Start.
 assert (Hc:2*h0+2<=cntA (S n) o) by (unfold h in N;(clear - N;lia)).
 rewrite (rest_split ka o _ h0 a1 _ K X1 Hc) in Start. fold h in Start.
 rewrite lin3f12_gap.six_gap in Start.
 assert (E6:L6K ka=(6*lin3b1_jump.LpN (PK ka))%N) by (rewrite <-lin3e0_fastphi.LpF_eq;reflexivity).
 rewrite E6 in Start.
 destruct (lin3xw6c_band.high_window_all ka i (2+t) K ltac:(lia) Ex2 Band P5) as (Lo & Up & i0 & I2 & Str).
 destruct t as [|d];[exfalso;lia|].
 replace (2+S d) with (d+3) in Lo,Up,Str,Ex2 by lia. rewrite <-Ei in Lo,Up,Str,Cap,Ex2,V2.
 replace (S d+1) with (d+2) in Cap by lia. replace (S d+2) with (d+3) in V2 by lia.
 destruct (lin3xu9_hstep.high_step ka nn K F i0 a1 d w Rr _ c A1 ltac:(clear - Fn a1;lia) ltac:(clear - T3;lia) ltac:(unfold expOK in *;(clear - A1 A4 Ex2 T3 a a1 ka;lia)) Cap V2 Lo Up I2 Str Gs Start)
   as (vs & g & p & rest & Rt & c1 & Run1 & Lv & Rear & At1).
 rewrite Ea in At1. replace (d+1) with (S d) in At1 by lia. rewrite Ei in *.
 replace (d+3) with (2+S d) in Ex2 by lia.
 assert (Cap':(capK ka<=tokJ ka i (S d+1))%Z) by (replace (S d+1) with (d+2) by lia;exact Cap).
 pose proof (cross_series o n h (S d) (L6K ka) A4 X N T3 Ex2 ltac:(fold ka a i;(clear - A1 A4 P5 a a1 i ka;lia)) Cap' (N.le_refl _)) as (_ & _ & Fits).
 destruct (finish_crossO o n (Lres (S n) Fb) h a (S d) (L6K ka) _ _ A4 ltac:(clear - T3;lia) X N Ex2 ltac:(fold ka i;(clear - A1 A4 P5 a a1 i ka;lia)) Fits (N.le_refl _) At1) as (dst & Run & End).
 exists vs. exists g. exists p. exists rest. exists Rt. exists dst. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run)|].
 split;[lia|]. split;[exact Rear|]. split;[exact A4|]. exact (conj X End).
Qed.
End lin3xw6c_cross.

Module lin3xw6c_site.
(* The site law of CrossFour for every 75/16 < R <= 5.
   fourHigh: 75 w < 16 * 2^pK and 2^pK <= 5 w, w = 1021*256*1021*measured. *)
Import lin3e221_loop lin3r_rules lin3e20_zone lin3e712_rest lin3e37_lean lin3e137_cnt lin3e223_token lin3e223_place lin3e308_test lin3e368_origin
 lin3e36_res lin3e92_inv lin3e83_law lin3e700_space lin3e787_after lin3e787_site lin3e96_ind lin3e224_class lin3e91_chain lin3e787_stop lin3e787_pair
 lin3f01_trail lin3f01_enter lin3f01_site lin3v09_head lin3e227_relay lin3e93_sweep lin3e705_end lin3e92_crossz lin3e224_rear lin3e35_kap lin3e17_val
 lin3b1_jump lin3e774_residue lin3xd9_head lin3xd9_step lin3xd9_tail lin3e222_pair lin3e223_cycle lin3h94_tail lin3xu9_two lin3xv3_num lin3xv3_cross.
Local Opaque upperP lin3e699_guard.lastTurn lin3e787_visit.lastRear previousGaps lin3e786_switch.secondToll trainRuns olderRuns trailIndex tailAt
 headFits.
Definition fourHigh k q : Prop := let w:=(1021*256*1021*lin3e699_pin.measured k q)%Z in (75*w<16*2^pK k /\ 2^pK k<=5*w)%Z.
Theorem four_dropsA n q rear c :
 let ka:=level n in let h:=S (S (S (S (18+4*q)))) in let a:=trailIndexO ka false h in let t:=S (S (3+2*(q+2))) in
 6<=ka -> q=lin3e699_guard.lastTurn ka -> chooseStop ka q=CrossFour -> fourHigh ka q -> pairSite n q rear CrossFour c ->
 exists vs g p rest Rt cr dst,c -[tm]->+ dst /\ 2<=length vs+1 /\
  dropsRearR ka vs g p rest Rt (olderRuns ka cr (trailRuns (previousGaps ka q) rear)) /\
  lin3f15_child.rearPrice ka cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK ka+3))=3 /\
  4<=a /\ firstIndex false h=i0K ka+a /\ expOK (i0K ka+(a-2)) (2+t) /\ (2^pK ka<=5*Yq ka (i0K ka+(a-2)) (2+t))%Z /\ (capK ka<=tokJ ka (i0K ka+(a-2)) (t+1))%Z /\
  lin3h94_tail.tailAtO false n (Lres (S n) (Fb1R (S n))) h a t (L6K ka) (trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka h a t K7 Eq Stop [Bd1 Bd2] (A & s & m & C & Bound & After).
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 pose proof (stop_exact ka q K7 (eq_sym Eq)) as Test. rewrite Stop in Test.
 destruct (turn_facts n q Room) as (K & J & E & I0 & F & Count).
 fold ka in K,J,E,I0,F,A,C,Bound,After.
 destruct (lin3f16_price.rear_price ka q s m K7 (eq_sym Eq) (proj1 Room) Stop C) as (RP & RN).
 set (k:=18+4*q) in *. set (d:=3+2*(q+2)) in *. rewrite <-J in Test. set (j:=firstIndex false k) in *.
 cbv zeta in RP,RN. fold j d in RP,RN.
 cbv beta iota zeta delta [stopSpec] in Test. destruct Test as (_ & En2 & En4 & Bad).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. destruct After as (_ & After).
 pose proof (four_valid _ _ _ E) as V.
 destruct (index_facts ka k 3 I0) as (I1 & A4 & X & Ei & Ea).
 replace (k+3) with (S (S (S k))) in I1,A4,X,Ei,Ea by lia.
 set (O:=trailRuns (previousGaps ka q) rear) in *.
 set (w0:=lowerGap ka j d (bigToken s m)) in *.
 rewrite <-older_runs in After.
 set (cr:=cycleRear ka j d w0) in *. set (w:=produced ka j d) in *.
 set (h0:=S (S (S k))) in *.
 assert (Ej:i0K ka+(trailIndexO ka false h0-2)=j+4).
 { clear - I1 I0. unfold trailIndexO,pairBase,j,h0,firstIndex,k in *. clear - I0 ka;lia. }
 assert (Ej2:i0K ka+(a-2)=j+6).
 { clear - I1 I0. unfold a,h,trailIndexO,pairBase,j,h0,firstIndex,k in *. lia. }
 unfold largeExp in E.
 assert (Ex2:expOK (j+6) (2+t)) by (unfold expOK,t;(clear - A4 E Ej Ej2 Eq I0 J K7 a d h0 j ka;lia)).
 assert (V1:valOKh ka (j+4) (t+1)) by (unfold t;replace (S (S d)+1) with (2+S d) by (clear - d;lia);apply V;(clear - d j;lia)).
 assert (V2:valOKh ka (j+6) (t+2)) by (unfold t;replace (S (S d)+2) with (2+S (S d)) by (clear - d;lia);apply V;(clear - d j;lia)).
 assert (U:Yq ka j (2+d)=lin3e699_pin.measured ka q) by (rewrite J;exact (lin3e699_guard.meter_formula ka (q+2))).
 pose proof (lin3e134_tok.Yq_j1 ka K j (2+d) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - A4 E Ej Ej2 Eq I0 J K7 a d h0 j ka;lia))) as B0.
 pose proof (lin3e134_tok.Yq_j1 ka K j (S (2+d)) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - A4 E Ej Ej2 Eq I0 J K7 a d h0 j ka;lia))) as B1.
 assert (Up6:forall y,(0<=lin3e134_tok.expZ j y)%Z -> Yq ka (j+6) y=(16777216*Yq ka j y)%Z).
 { intros y Hy. replace (j+6) with (j+2+2+2) by (clear - j;lia).
   rewrite !(lin3e134_tok.Yq_i2 ka K) by (unfold lin3e134_tok.expZ in *;(clear - Hy j;lia)). clear - j ka;lia. }
 assert (Y2:Yq ka (j+6) (2+t)=(1021*256*1021*lin3e699_pin.measured ka q)%Z).
 { unfold t. replace (2+S (S d)) with (S (S (2+d))) by (clear - d;lia). rewrite Up6 by (unfold lin3e134_tok.expZ;(clear - A4 E Ej Ej2 Eq I0 J K7 a d h0 j ka;lia)). clear - A4 B0 B1 Ej Ej2 I0 U a d h0 j ka;lia. }
 assert (Mp:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;(clear - ka;lia)).
 assert (Cp:(capK ka<=tokJ ka (j+6) (t+1))%Z).
 { unfold t. replace (S (S d)+1) with (S (2+d)) by lia. apply (proj2 (lin3e134_tok.cross_Y ka K (j+6) (S (2+d)) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - A4 Ej Ej2 Eq I0 J a d h0 j ka;lia)))).
   rewrite Up6 by (unfold lin3e134_tok.expZ;(clear - A4 E Ej Ej2 Eq I0 J K7 a d h0 j ka;lia)). clear - A4 B0 B1 Bd1 Bd2 Ej Ej2 I0 Mp U a d h0 j ka;lia. }
 destruct (lin3f14_gap.cycle_band ka j d K En2 En4) as ((G1 & G2) & G3). fold w in G1,G2,G3.
 assert (Gs:gapSizeR ka w).
 { pose proof (lin3xu9_lift.upper_square ka K) as Uq. unfold lin3e774_residue.scale in Uq. rewrite <-!lin3e93_sweep.p4_eq in Uq. unfold gapSizeR. split;[|exact G3]. split;[exact G1|]. clear - A4 Ej Ej2 G2 G3 I0 Uq a h0 j ka w;lia. }
 rewrite <-Ej in V1. rewrite <-Ej2 in V2,Ex2,Y2,Cp.
 assert (Fn:trailIndexO ka false h0+1<=pairBase ka false k+10) by (clear - I1 I0;unfold trailIndexO,pairBase,h0,firstIndex,k in *;lia).
 destruct (lin3xw6c_cross.cross_tailA false n (Fb1R (S n)) h0 t w (olderRuns ka cr O) c (pairBase ka false k+10) I1 F Fn ltac:(unfold t;(clear - A4 Ej Ej2 Eq I0 a d h0 j ka;lia)) ltac:(change (S (S (S k))) with h0;unfold h0;clear - Cnt;lia)
   V1 V2 Ex2 ltac:(fold ka h a;rewrite Y2;exact Bd1) ltac:(fold ka h a;rewrite Y2;exact Bd2) Cp Gs After)
  as (vs & g & p & rest & Rt & dst & Run & Lv & Rear & A4' & X' & At).
 exists vs. exists g. exists p. exists rest. exists Rt. exists cr. exists dst. split;[exact Run|]. split;[exact Lv|]. split;[exact Rear|]. split;[exact RP|]. split;[exact RN|]. split;[exact A4'|]. split;[exact X'|].
 split;[exact Ex2|]. split;[rewrite Y2;exact Bd2|]. split;[exact Cp|exact At].
Qed.
End lin3xw6c_site.

Module lin3ya9_plan.
(* A late trail is an ordinary trail one pair further.
   tailLate (lin3xe0_trail), the trail behind a late or nested head at pair h, is tailAt (lin3f01_trail) at pair S h with the head token L6K and the late object in the rear.
   So every law about an ordinary trail with a free rear (the child's site and stop interface, lin3f02_last.tail_child) applies to it.  No register, no window. *)
Import Individual62 lin3r_rules lin3e221_loop lin3e705_end lin3e478_moves lin3e108_l1s lin3e36_res lin3e37_lean lin3xe0_trail lin3f01_trail
 lin3e706_single lin3e137_cnt lin3e35_kap lin3e92_inv lin3e92_crossz lin3e83_law lin3e134_fast lin3e134_inst.
Lemma genR_step c p k : forall x a w acc,exists hd,genR c p x (S k) a w acc=hd::genR c p x k a w acc.
Proof.
 induction k as [|k IH];intros x a w acc;[eexists;reflexivity|].
 change (genR c p x (S (S k)) a w acc) with (let mW:=upF c x 8 a w in genR c p (x+8) (S k) (fst mW) (snd mW) ((fst mW,vSW c p (x+8*Z.of_nat (fst mW+1)) (1021*snd mW),snd mW)::acc))%Z.
 change (genR c p x (S k) a w acc) with (let mW:=upF c x 8 a w in genR c p (x+8) k (fst mW) (snd mW) ((fst mW,vSW c p (x+8*Z.of_nat (fst mW+1)) (1021*snd mW),snd mW)::acc))%Z.
 cbv zeta. apply IH.
Qed.
Lemma plan_tail ka y v : List.tl (plan ka y (S v))=plan ka y v.
Proof.
 unfold plan,endW. destruct (genR_step (cqK ka) (2*pK ka+2) (S v) (2*Z.of_nat ka+y) 0 1 [])%Z as (hd & E). rewrite E. reflexivity.
Qed.
Section Late.
Variables n h a t:nat.
Local Notation m := (S n).
Local Notation k := (level n).
Hypothesis N : 2*S h+4<=cntA m false.
Hypothesis A4 : 4<=a.
Hypothesis U2 : 2<=turnsLeft m h.
Lemma turns_next : turnsLeft m h=S (turnsLeft m (S h)).
Proof. destruct (turns_spec m h ltac:(lia)) as (_ & L1). destruct (turns_spec m (S h) N) as (_ & L2). lia. Qed.
Lemma late_objs : lateObjs n h a t=trlO k (i0K k+(a+2-2)) t (L6K k) [] (finalPlan n (S h)).
Proof.
 unfold lateObjs,finalPlan. cbv zeta. pose proof turns_next as E. rewrite E in *.
 destruct (turnsLeft m (S h)) as [|v];[lia|]. replace (S (S v)-1) with (S v) by lia. replace (S v-1) with v by lia. rewrite plan_tail.
 replace (i0K k+(a-2)+2) with (i0K k+(a+2-2)) by lia. reflexivity.
Qed.
Theorem late_ordinary l R dst : tailLate n l h a t R dst -> tailAt n l (S h) (a+2) t (L6K k) R dst.
Proof.
 unfold tailLate,tailAt. cbv zeta. rewrite late_objs,trlG_six. unfold finalPlan. rewrite turns_next.
 replace (a+2*S (turnsLeft m (S h))) with (a+2+2*turnsLeft m (S h)) by lia. exact (fun H=>H).
Qed.
Lemma late_runs R : runsL k (lateObjs n h a t) R=rearRuns n (S h) (a+2) t (L6K k) R.
Proof. rewrite late_objs. reflexivity. Qed.
End Late.
End lin3ya9_plan.

Module lin3ya9_site.
(* CrossFour from the shift on, for any origin of the pairs (o = true is the line).
   four_slot : from lin3i39_tail.beforeShiftO to the slot behind the closed crossing: the shorter child's word in `produced`, then the older rows with a
   payable gap. The CrossFour laws start here. *)
Import lin3r_rules lin3r_round lin3k_phi lin3b2_rle lin3e13_turn lin3e20_asc lin3e93_sweep lin3h05_origin lin3h07_shift lin3e223_cycle lin3e222_pair
 lin3e787_stop lin3e787_first lin3e787_after lin3e221_loop lin3e223_place lin3e223_token lin3e224_rear lin3e227_relay lin3e222_child lin3h94_tail
 lin3f01_enter lin3e137_cnt lin3e35_kap lin3e83_law lin3e224_class lin3e308_test lin3e92_inv lin3e36_res lin3e36_resK lin3e96_ind lin3e368_origin
 lin3e221_place lin3e92_crossz lin3xv3_num.
Local Opaque lin3e525_bridge.freeAt upperP freeAtO.
Local Notation prepared o n Q := (first_dateO o (level n)<=Q /\ 2*pairsO o (S Q)<=cntA (S n) o /\ 2*pairsO o Q+12<=cntA (S n) o /\ fitsK (level n) (pairBase (level n) o (pairsO o Q)+10)).
Theorem four_slot o n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S k)) in let a:=trailIndexO ka o h in
 7<=ka -> prepared o n Q -> stopSpec ka j d CrossFour -> lin3i39_tail.beforeShiftO o n Fb Q (den Rr 0inf) c ->
 exists cr mid,c -[tm]->+ mid /\ lin3f15_child.rearPrice ka cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK ka+3))=3 /\
  slot n o h (S (S d)) (Placed (produced ka j d)) (Lres (S n) Fb) (den (lin3f01_enter.olderRuns ka cr Rr) 0inf) mid /\
  largeExp ka j d /\ i0K ka+4<=firstIndex o h /\ 4<=a /\ firstIndex o h=i0K ka+a /\ i0K ka+(a-2)=j+4 /\ a<=pairBase ka o k+10 /\ lin3xv3_num.gapSizeR ka (produced ka j d).
Proof.
 intros ka k j d h a K7 (L & Count & Room2 & F) Test Bf. change (first_dateO o ka<=Q) in L. pose proof Bf as (Gt & _). destruct Bf as (A & s & x & Bs & a0 & R0 & C & G & Ge & Gap & ->).
 fold ka in A,C.
 assert (K:3<=ka) by lia.
 assert (Og:origin o<=1) by (destruct o;cbn [origin];lia).
 destruct (next_date o Q) as (Nk & Ni & Nt).
 pose proof (index_line o Q) as Id.
 assert (H0:i0K ka+4<=firstIndex o k).
 { pose proof L as L'. apply correct_dateO in L'. unfold firstIndex,k,pairsO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). lia. }
 rewrite Nk in Count. fold k in Count.
 pose proof Test as (En & Pay2 & Three & Bad).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (a0-2)) _) in Gap.
 assert (Ej:nextEight (indexO o Q+8)=firstIndex o k).
 { unfold relayIndex in Id. unfold nextEight,k. lia. }
 destruct (place_first n o k _ (indexO o Q+8) (S (S (countO o Q))) (Lres (S n) Fb) (den R0 0inf)
    s x (repeat Tp (S (N.to_nat (a0-2)))) Bs _
    H0 ltac:(unfold nextEight in Ej;lia) Count F (le_n _) A En C eq_refl G Gap) as (Bound & mid & Move & Placed).
 fold ka j d in Bound,Placed,Move.
 set (w:=lowerGap ka j d (bigToken s x)) in *.
 destruct (run_after_first n o k _ d w (Lres (S n) Fb) (den Rr 0inf) mid CrossFour ltac:(fold ka;lia) Count F (le_n _)
   ltac:(fold ka;rewrite <-Ej;exact Test) ltac:(fold ka;rewrite <-Ej;exact En) Bound Placed) as (mid2 & Move2 & After).
 cbv beta iota zeta delta [afterFirst] in After. fold ka in After. rewrite <-Ej in After. fold j w in After.
 destruct After as (Funded & After).
 assert (Lg:largeExp ka j d).
 { pose proof L as L'. apply correct_dateO in L'. unfold largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 destruct (lin3v20_price.rear_priceG ka _ _ j d s x K7 Gt C (lin3v20_price.spec_gates ka j d K7 Lg Test)) as (RP & RN).
 cbv zeta in RP,RN. fold w in RP,RN.
 set (cr:=cycleRear ka j d w) in *.
 rewrite <-lin3f01_enter.older_runs in After.
 assert (Facts:i0K ka+4<=firstIndex o h /\ 4<=a /\ firstIndex o h=i0K ka+a /\
   i0K ka+(a-2)=j+4 /\ a<=pairBase ka o k+10).
 { pose proof L as L'. apply correct_dateO in L'. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K in *.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H L' Og ka; lia). }
 destruct (lin3f14_gap.cycle_band ka j d K Pay2 Three) as ((G1 & G2) & G3).
 assert (Gs:gapSizeR ka (produced ka j d)).
 { pose proof (lin3xu9_lift.upper_square ka K) as Uq. unfold lin3e774_residue.scale in Uq. rewrite <-!lin3e93_sweep.p4_eq in Uq. unfold gapSizeR. split;[|exact G3]. split;[exact G1|]. lia. }
 exists cr,mid2. split;[|split;[exact RP|split;[exact RN|split;[exact After|split;[exact Lg|]]]]].
 - refine (progress_evstep_trans _ _ _ _ _ Move2).
   unfold Walk,freeLeftO. fold ka. rewrite (proj2 (Nat.ltb_ge _ _) L).
   unfold lin3w_wipe.CHr in Move.
   pose proof (lin3r_round.rs_repP (S (N.to_nat (a0-2))) [] (den R0 0inf)) as U.
   rewrite app_nil_r in U. rewrite U in Move.
   replace (N.to_nat a0) with (S (S (N.to_nat (a0-2)))) by lia.
   replace (S (S (S (S (countO o Q))))) with (twoExtra (S (S (countO o Q)))) by (unfold twoExtra;lia).
   exact Move.
 - destruct Facts as (F1 & F2 & F3 & F4 & F5). repeat (split;[assumption|]). exact Gs.
Qed.
End lin3ya9_site.

Module lin3ya9_ltrail.
(* The late and nested late CrossFour site for any origin of the pairs (o = true is the line), any Fall chain.
   finish_cross_fallO : lin3xw6_trail.finish_cross_fallE with the origin free, the result written as an ordinary trail one pair further (tailAtO at S h,
   head token L6K, the late object in the rear). *)
Import lin3r_rules lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s lin3e37_lean lin3e9_unit lin3e137_cnt
 lin3e134_fast lin3e134_era lin3e368_origin lin3e451_pairs lin3e705_trail lin3e705_end lin3f01_tight lin3f01_trail lin3e134_tok lin3e134_pat
 lin3e108_l1b lin3e134_end lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves lin3b1_jump lin3e89_tokj lin3e93_sweep lin3e108_end lin3xe0_step
 lin3v09_head lin3xv8_fstep lin3xe0_trail lin3h05_origin lin3h94_tail lin3h94_fold lin3e787_stop lin3e227_relay lin3e223_place lin3e224_class
 lin3e308_test.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem finish_cross_fallO o Hs bs Lf g n l h a t R R2 c :
 let k:=level n in let i:=i0K k+(a-2) in
 6<=k -> 4<=a -> 1<=t -> firstIndex o h=i0K k+a -> 2*S h+4<=cntA (S n) o ->
 expOK i (2+t) -> (2^pK k<=1280*Yq k i (2+t))%Z ->
 (capK k<=tokJ k (i+2) (t+1))%Z -> lin3xw6_chain.headOK k (tokJ k (i+2) (t+2)) Hs bs Lf g ->
 lin3b2_rle.den R 0inf=lin3e9_inv.trailR Hs (lin3b2_rle.den R2 0inf) ->
 TrL k a t (L6K k) [] R (restAt k o (cntA (S n) o) h l) c ->
 exists dst,c -[tm]->* dst /\ tailAtO o n l (S h) (a+2) t (L6K k) (fallObjE k (tokJ k (i+2) (t+2)) bs Lf g [] R2) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  seriesL k t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO k (i0K k+(a+2-2)) t (L6K k) [] (finalPlanO o n (S h))).
Proof.
 intros k i K7 A T X N0 E Y Cp Le ER Start.
 set (m:=S n) in *. assert (N:2*h+4<=cntA m o) by (clear - N0;lia). destruct (turns_specO o m (S h) N0) as (U1 & L1). set (u1:=turnsLeftO o m (S h)) in *. set (u:=turnsLeftO o m h) in *.
 assert (K:3<=k) by lia.
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_specO o m h N) as (U & L). fold u in U,L.
 assert (Z:cntA m o+origin o=i0K k+a+2*u+leftCountO o m)
   by (unfold firstIndex in X;lia).
 pose proof (align_lastO o m i u ltac:(unfold i;(clear - A Z k m u;lia))) as H. rewrite M in H.
 destruct (seed_casesO o m) as (B & D). rewrite M in D.
 pose proof (fits_endO o m a u A ltac:(rewrite M;exact Z)) as F. rewrite M in F.
 assert (UU:turnsLeftO o m h=u) by reflexivity. destruct u as [|v];[lia|].
 pose proof (count_tight k i t _ _ v B D E H Y) as J.
 assert (Exp:expOK i (t+1)) by (unfold expOK in *;(clear - A E T i k; lia)).
 assert (Ex2:expOK (i+2) (t+2)) by (unfold expOK in *;lia).
 destruct Le as (Dr & Fl & W6).
 destruct (all_schedules k (tailOffsetO o m) (tailSeedO o m) v B D) as (_ & _ & (tl & Eq) & Ck).
 fold (firstCount k (tailOffsetO o m) (tailSeedO o m) v) in Eq,Ck. set (mm:=firstCount k (tailOffsetO o m) (tailSeedO o m) v) in *.
 pose proof (Ck (mm+2) (le_n _)) as Chk.
 replace (start_at k (tailOffsetO o m)+8*Z.of_nat v+8)%Z with (pK k+6-4*Z.of_nat i)%Z in Chk by lia.
 pose proof (proj1 (chkW_ok _ _ _ _ _ Chk)) as S0. rewrite Eq in S0.
 assert (Pl:exists op,plan k (tailOffsetO o m) v=(mm,op)::map fst tl /\
    chkS (cqK k) (2*pK k+2) (pK k+6-4*Z.of_nat i) (mm+2) ((mm,op)::map fst tl)=true).
 { unfold plan. rewrite Eq. unfold entry in S0 |- *. cbn [List.map fst] in S0 |- *. eexists. split;[reflexivity|exact S0]. }
 destruct Pl as (op & Pl & S1).
 destruct (head_late k K i mm op _ t S1 J Exp Cp W6) as (Nm & M1 & Eo & Hh & Cap & Lo & Hi & Ok).
 replace (mm+3) with (t+2) in Lo,Hi by (clear - A Nm k mm; lia).
 pose proof (plan_length k (tailOffsetO o m) v) as Len. rewrite Pl in Len. cbn [length] in Len.
 set (ms:=map fst tl) in *.
 unfold restAt in Start. rewrite X,L in Start.
 replace (2*h+2*S v+leftCountO o m-2*h) with (2*S v+leftCountO o m) in Start by (clear - A L L1 N0 UU m u1; lia).
 rewrite (pair_suffix k l (S v) a (leftCountO o m) K) in Start.
 rewrite <-Len in Start.
 match type of Start with TrL _ _ _ _ _ _ (lin3e26_step.resS26 ?r _) _ => set (rest:=r) in * end.
 match type of Start with TrL _ _ _ _ _ _ (lin3e26_step.resS26 _ (lin3e30_gen.chks ?p ?q ?s _ _)) _ =>
  assert (Start1:TrL k a t (L6K k) [] R (lin3e26_step.resS26 (lin3e26_step.resS26 rest (lin3e30_gen.chks p q s (S (S a)) (length ms))) (lin3e30_gen.chks p q s a 1)) c) by exact Start end.
 clear Start.
 assert (G4:(4096<=L6K k)%N).
 { pose proof (lin3w24_room.six_value k) as Sx. pose proof (proj1 (lin3xe0_num.a_big k K7)) as Ab.
   set (x:=(2^pK k)%Z) in *. clearbody x.
   assert (X1:(x<=x*x)%Z) by (apply Z.le_mul_diag_r;(clear - Ab; lia)).
   assert (X2:(x*x<=x*x*x)%Z) by (apply Z.le_mul_diag_r;(first [clear - A Ab; lia | clear - Ab; lia | lia])).
   assert (X3:(x*x*x<=x*x*x*x)%Z) by (apply Z.le_mul_diag_r;(first [clear - A Ab; lia | clear - Ab; lia | lia])).
   clear - Sx Ab X1 X2 X3. lia. }
 destruct (fall_stepE k _ K F a t mm (L6K k) R R2 _ _ _ _ _ _ c A ltac:((clear - A L L1 U1 UU m u1; lia)) M1 Nm Exp Hh Cap
   ltac:(replace (mm+3) with (t+2) by (clear - A Nm k mm; lia);exact Lo) ltac:(replace (mm+3) with (t+2) by (clear - A Nm k mm; lia);exact Hi) G4
   ltac:(replace (mm+3) with (t+2) by (clear - A Nm k mm; lia);exact Dr) ltac:(replace (mm+3) with (t+2) by (clear - A Nm k mm; lia);exact Fl) ER Start1) as (c1 & R1 & I1).
 replace (mm+3) with (t+2) in I1 by (clear - A Nm k mm; lia). replace (mm+1) with t in I1 by (clear - A Nm k mm; lia).
 replace (S (S a)) with (a+2) in I1 by lia.
 assert (Ei:i0K k+(a+2-2)=i+2) by (unfold i;(clear - A k; lia)).
 destruct (trl_era k _ K F ms (a+2) t (L6K k) [] _ rest c1 ltac:((clear - A; lia)) ltac:((clear - A L L1 Len U1 k m ms u1; lia)) ltac:(rewrite Ei;unfold expOK in *;(clear - Exp i; lia))
   ltac:(rewrite Ei;replace t with (mm+1) by (clear - A Nm k mm; lia);exact Ok) I1) as (dst & R2' & End).
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ R1) R2')|].
 pose proof (last_count k (tailOffsetO o m) (tailSeedO o m) v t B D) as Lc0. rewrite Pl in Lc0. cbn [trlN] in Lc0.
 replace (mm+1) with t in Lc0 by (clear - A Nm k mm; lia).
 assert (Ser:seriesL k t (tailSeedO o m+1) (S v) (trlO k (i+2) t (L6K k) [] ms)).
 { pose proof (lin3f11_trail.plan_spaceW k (tailOffsetO o m) (tailSeedO o m) v t B D ltac:(fold mm;(clear - Nm mm; lia))) as Sp. rewrite Pl in Sp. destruct Sp as (_ & Sp).
   replace (mm+1) with t in Sp by (clear - A Nm k mm; lia).
   pose proof (trail_extendL k t ms K (i+2) t 1 [] (baseL k t T) Sp ltac:(unfold expOK in *;(clear - Exp i; lia)) Cp ltac:(replace t with (mm+1) by (clear - A Nm k mm; lia);exact Ok)) as Q.
   rewrite Lc0 in Q. replace (S v) with (1+length ms) by (clear - A Len k ms; lia). exact Q. }
 assert (Uv:u1=v) by (clear - L L1;lia).
 assert (Ms:plan k (tailOffsetO o m) (u1-1)=ms).
 { rewrite Uv. rewrite <-(lin3ya9_plan.plan_tail k (tailOffsetO o m) (v-1)). replace (S (v-1)) with v by (clear - U1 Uv;lia). rewrite Pl. reflexivity. }
 split;[|split;[fold m;fold u1;(clear - A Uv k u1; lia)|unfold finalPlanO;fold m k u1;rewrite Ms,Ei;exact Ser]].
 unfold tailAtO. cbv zeta. fold m k. fold u1. rewrite Ms,trlG_six.
 pose proof (last_count k (tailOffsetO o m) (tailSeedO o m) v t B D) as Lc. rewrite Pl in Lc. cbn [trlN] in Lc.
 replace (mm+1) with t in Lc by (clear - A Nm k mm; lia). rewrite Lc,trlG_six in End.
 replace (a+2+2*length ms) with (a+2+2*u1) in End by (clear - A Len Uv k ms u1; lia). subst rest.
 replace (a+2*S (length ms)) with (a+2+2*u1) in End by (clear - A Len Uv k ms u1; lia). exact End.
Qed.
End lin3ya9_ltrail.

Module lin3yb2_site.
(* The late and nested late site from any closed crossing's slot, the slot's rear Rp an argument, any origin of the pairs.
   late_slot       : a slot at pair h with gap w (Placed w) and any rear Rp becomes the ordinary trail at pair h+1 (head token L6K, train A mm+1 markers shorter, then w and Rp).
   two_fallO       : CrossTwo (pair k+1, index two on, gap lowerGap, rear = the older rows), from the state behind the crossing;  two_fall_line: from the line's shift;  two_fall_pair: from the pair site of the three other routes.
   four_fallO_again: the late CrossFour trail as the instance CrossFour (pair k+3, index six on, gap produced, rear = the older word). *)
Import lin3r_rules lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s lin3e37_lean lin3e9_unit lin3e137_cnt
 lin3e134_fast lin3e134_era lin3e368_origin lin3e451_pairs lin3e705_trail lin3e705_end lin3f01_tight lin3f01_trail lin3e134_tok lin3e134_pat
 lin3e108_l1b lin3e134_end lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves lin3b1_jump lin3e89_tokj lin3e93_sweep lin3e108_end lin3xe0_step
 lin3v09_head lin3xv8_fstep lin3xe0_trail lin3h05_origin lin3h94_tail lin3h94_fold lin3e787_stop lin3e227_relay lin3e223_place lin3e224_class
 lin3e308_test lin3ya9_ltrail lin3e221_place lin3e222_child lin3e222_pair lin3e223_cycle lin3e224_rear lin3e220_choice lin3e223_token lin3f01_site
 lin3e787_after lin3e787_pair lin3e787_site.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation run := lin3b2_rle.run.
Theorem late_slot o mm bs Lf g n Fb h i t w (Rp:list run) F c :
 let ka:=level n in let a:=trailIndexO ka o h in let T:=tokJ ka (i+2) (t+2) in
 6<=ka -> 1<=t -> i0K ka+4<=firstIndex o h -> lin3e36_resK.fitsK ka F -> a<=F -> 4<=a -> firstIndex o h=i0K ka+a -> i0K ka+(a-2)=i -> 2*S h+4<=cntA (S n) o ->
 valOKh ka i (t+1) -> expOK i (2+t) -> (2^pK ka<=1280*Yq ka i (2+t))%Z -> (capK ka<=tokJ ka (i+2) (t+1))%Z ->
 S mm<=PK ka -> lin3xw6_chain.headOK ka T (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g ->
 slot n o h t (Placed w) (lin3e96_ind.Lres (S n) Fb) (lin3b2_rle.den Rp 0inf) c ->
 exists dst,c -[tm]->* dst /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) (S h) (a+2) t (L6K ka) (fallObjE ka T bs Lf g [] (lin3xw6_site.shortTrainN ka (S mm) w Rp)) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  seriesL ka t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))).
Proof.
 intros ka a T K7 T1 I1 Ft Fn A4 X Ei N V1 Ex Price Cp Mb Wn Sl.
 destruct (placed_trailO o n h t w (lin3e96_ind.Lres (S n) Fb) Rp c F I1 Ft Fn T1 ltac:(fold ka a;rewrite Ei;exact V1) Sl) as (_ & Start).
 fold ka a in Start. rewrite lin3f12_gap.six_gap in Start.
 destruct (finish_cross_fallO o _ bs Lf g n (lin3e96_ind.Lres (S n) Fb) h a t _ (lin3xw6_site.shortTrainN ka (S mm) w Rp) c K7 A4 T1 X N ltac:(fold ka;rewrite Ei;exact Ex) ltac:(fold ka;rewrite Ei;exact Price) ltac:(fold ka;rewrite Ei;exact Cp)
   ltac:(fold ka;rewrite Ei;exact Wn) (lin3xw6_site.train_firstN ka (S mm) w _ Mb) Start) as (dst & Run & End & Tu & Ser).
 fold ka in End,Ser. rewrite Ei in End. exists dst. exact (conj Run (conj End (conj Tu Ser))).
Qed.
Local Notation prepared o n Q := (first_dateO o (level n)<=Q /\ 2*pairsO o (S Q)<=cntA (S n) o /\ 2*pairsO o Q+12<=cntA (S n) o /\ lin3e36_resK.fitsK (level n) (pairBase (level n) o (pairsO o Q)+10)).
(* CrossTwo *)
Theorem two_fallO o mm bs Lf g n Fb Q (Rr:list run) s x c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let t:=S d in let T:=tokJ ka (j+2) (t+2) in let w:=lowerGap ka j d (bigToken s x) in
 6<=ka -> first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> lin3e36_resK.fitsK ka (pairBase ka o k+10) -> stopSpec ka j d CrossTwo ->
 (60*Yq ka (j+2) (2+t)<13*2^pK ka)%Z -> S mm<=PK ka -> (expOK (j+2) (t+2) -> lin3xw6_chain.headOK ka T (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g) ->
 lin3e224_rear.carryData ka (indexO o Q+8) (S (S (countO o Q))) s x -> lin3e223_cycle.gates ka (indexO o Q+8) (S (S (countO o Q))) -> (2*lin3e93_sweep.p4 (upperP ka)<=Z.of_nat w)%Z ->
 slot n o h t (Placed w) (lin3e96_ind.Lres (S n) Fb) (lin3b2_rle.den Rr 0inf) c ->
 exists dst,c -[tm]->* dst /\ lin3xv3_num.gapSizeR ka w /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) (S h) (a+2) t (L6K ka) (fallObjE ka T bs Lf g [] (lin3xw6_site.shortTrainN ka (S mm) w Rr)) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  seriesL ka t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))) /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*S h+4<=cntA (S n) o /\ expOK (j+2) (t+2).
Proof.
 intros ka k j d h a t T w K7 L Room2 F (One & Bad) Lo Mb Win C A Bound Sl.
 assert (K:3<=ka) by (clear - K7;(clear - K7 ka; lia)). assert (Og:origin o<=1) by (destruct o;cbn [origin];(clear;lia)).
 assert (Lg:lin3e224_class.largeExp ka j d).
 { pose proof L as L'. apply correct_dateO in L'. unfold lin3e224_class.largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as V. unfold lin3e224_class.largeExp in Lg.
 assert (Fa:i0K ka+4<=firstIndex o h /\ 4<=a /\ firstIndex o h=i0K ka+a /\ i0K ka+(a-2)=j /\ a<=pairBase ka o k+10).
 { pose proof L as L'. apply correct_dateO in L'. unfold a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K.
   pose proof (Nat.Div0.mul_div_le ka 2). (clear - H L' Og ka; lia). }
 destruct Fa as (I1 & A4 & X & Ei & Fn).
 assert (Mp:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;(clear - ka;lia)).
 assert (N:2*S h+4<=cntA (S n) o) by (unfold h;clear - Room2;lia).
 assert (Ex2:expOK (j+2) (t+2)) by (unfold expOK,t;lia).
 assert (Ex:expOK j (2+t)) by (unfold expOK,t;(clear - A4 K7 Lg a d j ka;lia)).
 assert (V1:valOKh ka j (t+1)) by (unfold t;replace (S d+1) with (2+d) by lia;apply V;lia).
 assert (Price:(2^pK ka<=1280*Yq ka j (2+t))%Z).
 { apply (lin3f01_enter.cross_fail ka j t K);[unfold t;apply V;lia|exact Ex|exact Bad]. }
 pose proof (lin3e134_tok.Yq_j1 ka K (j+2) (1+t) ltac:(clear - A4 a d t;lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - A4 K7 Lg a d j ka t;lia))) as B1.
 pose proof (lin3e134_tok.Yq_i2 ka K j (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) as Y5.
 assert (Cp:(capK ka<=tokJ ka (j+2) (t+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y ka K (j+2) (t+1) ltac:(clear - A4 a d t;lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - A4 Ei K7 Lg X a d h j ka t;lia)))).
   replace (2+t) with (S (1+t)) in Lo,Y5,Price by (clear - t;lia). replace (t+1) with (1+t) by lia. clear - A4 B1 Lo Mp Y5 a j ka t;lia. }
 destruct (late_slot o mm bs Lf g n Fb h j t w Rr (pairBase ka o k+10) c K7 ltac:(unfold t;clear;lia) I1 F Fn A4 X Ei N V1 Ex Price Cp Mb (Win Ex2) Sl) as (dst & Run & End & Tu & Ser).
 exists dst. split;[exact Run|]. split;[|exact (conj End (conj Tu (conj Ser (conj A4 (conj X (conj N Ex2))))))].
 clear - K K7 C A One Bound.
 exact (lin3xu9_lift.gap_wide ka w K (lin3xu9_site.gap_two ka _ _ j d s x K One eq_refl eq_refl C A Bound)).
Qed.
Theorem two_fall_line o mm bs Lf g n Fb Q (Rr:list run) c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S k in let a:=trailIndexO ka o h in let t:=S d in let T:=tokJ ka (j+2) (t+2) in
 6<=ka -> prepared o n Q -> stopSpec ka j d CrossTwo ->
 (60*Yq ka (j+2) (2+t)<13*2^pK ka)%Z -> S mm<=PK ka -> (expOK (j+2) (t+2) -> lin3xw6_chain.headOK ka T (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g) ->
 lin3i39_tail.beforeShiftO o n Fb Q (lin3b2_rle.den Rr 0inf) c ->
 exists dst w,c -[tm]->+ dst /\ lin3xv3_num.gapSizeR ka w /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) (S h) (a+2) t (L6K ka) (fallObjE ka T bs Lf g [] (lin3xw6_site.shortTrainN ka (S mm) w Rr)) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  seriesL ka t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))) /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*S h+4<=cntA (S n) o /\ expOK (j+2) (t+2).
Proof.
 intros ka k j d h a t T K7 (L & Count & Room2 & F) Test Lo Mb Win Bs.
 destruct (lin3v20_cross2.cross_shift o n Fb Q Rr c L Count F (proj1 Test) Bs) as (c0 & Run & (A & s & x & C & Bound & Sl)).
 destruct (two_fallO o mm bs Lf g n Fb Q Rr s x c0 K7 L Room2 F Test Lo Mb Win C A Bound Sl) as (dst & Run2 & Q0).
 exists dst. eexists. split;[exact (progress_evstep_trans _ _ _ _ Run Run2)|exact Q0].
Qed.
Theorem two_fall_pair mm bs Lf g n q rear c :
 let ka:=level n in let k:=18+4*q in let j:=20+8*(q+2) in let d:=3+2*(q+2) in
 let h:=19+4*q in let a:=trailIndexO ka false h in let t:=S d in let T:=tokJ ka (j+2) (t+2) in
 6<=ka -> q=lin3e699_guard.lastTurn ka -> stopSpec ka j d CrossTwo ->
 (60*Yq ka (j+2) (2+t)<13*2^pK ka)%Z -> S mm<=PK ka -> (expOK (j+2) (t+2) -> lin3xw6_chain.headOK ka T (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g) ->
 lin3e787_pair.pairSite n q rear CrossTwo c ->
 exists dst w,c -[tm]->* dst /\ lin3xv3_num.gapSizeR ka w /\
  tailAtO false n (lin3e96_ind.Lres (S n) (lin3e91_chain.Fb1R (S n))) (S h) (a+2) t (L6K ka) (fallObjE ka T bs Lf g [] (lin3xw6_site.shortTrainN ka (S mm) w (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear))) dst /\
  turnsLeftO false (S n) h=S (turnsLeftO false (S n) (S h)) /\
  seriesL ka t (tailSeedO false (S n)+1) (turnsLeftO false (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO false n (S h))) /\
  4<=a /\ firstIndex false h=i0K ka+a /\ 2*S h+4<=cntA (S n) false /\ expOK (j+2) (t+2).
Proof.
 intros ka k j d h a t T K7 Eq Test Lo Mb Win (A & s & x & C & Bound & After). fold ka in A,C,Bound,After.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 destruct (lin3f01_site.turn_facts n q Room) as (K & J & _ & _ & F & _). fold ka in K,J,F.
 pose proof (proj1 Room) as L. fold ka in L.
 cbv beta iota zeta delta [lin3e787_after.afterFirst] in After. fold ka in After.
 assert (Ej:nextEight (indexO false q+8)=j) by (unfold nextEight,indexO,j;cbn [origin];lia).
 assert (Ed:twoExtra (S (S (countO false q)))=d) by (unfold twoExtra,countO,d;cbn [origin];lia).
 assert (Ej2:firstIndex false (18+4*q)=j) by (unfold j,firstIndex;cbn [origin];lia).
 pose proof (two_fallO false mm bs Lf g n (lin3e91_chain.Fb1R (S n)) q (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) s x c) as W.
 cbv zeta in W. fold ka in W. rewrite Ej,Ed in W. change (S (pairsO false q)) with h in W. change (pairsO false q) with (18+4*q) in W. rewrite Ej2 in Bound,After.
 destruct (W K7 ltac:(exact L) Cnt F Test Lo Mb Win C A Bound After) as (dst & Q0). exists dst. eexists. exact Q0.
Qed.
(* CrossFour as the instance *)
Theorem four_fallO_again o mm bs Lf g n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S k)) in let a:=trailIndexO ka o h in let t:=S (S d) in let T:=tokJ ka (j+6) (t+2) in
 7<=ka -> prepared o n Q -> stopSpec ka j d CrossFour ->
 (60*Yq ka (j+6) (2+t)<13*2^pK ka)%Z -> S mm<=PK ka -> (expOK (j+6) (t+2) -> lin3xw6_chain.headOK ka T (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g) ->
 lin3i39_tail.beforeShiftO o n Fb Q (lin3b2_rle.den Rr 0inf) c ->
 exists dst cr w,c -[tm]->+ dst /\ lin3f15_child.rearPrice ka cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK ka+3))=3 /\ lin3xv3_num.gapSizeR ka w /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) (S h) (a+2) t (L6K ka) (fallObjE ka T bs Lf g [] (lin3xw6_site.shortTrainN ka (S mm) w (lin3f01_enter.olderRuns ka cr Rr))) dst /\
  turnsLeftO o (S n) h=S (turnsLeftO o (S n) (S h)) /\
  seriesL ka t (tailSeedO o (S n)+1) (turnsLeftO o (S n) h) (trlO ka (i0K ka+(a+2-2)) t (L6K ka) [] (finalPlanO o n (S h))) /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*S h+4<=cntA (S n) o /\ expOK (j+6) (t+2).
Proof.
 intros ka k j d h a t T K7 Pr Test Lo Mb Win Bs. pose proof Pr as (_ & _ & Room2 & F). fold ka k in F. fold k in Room2.
 destruct (lin3ya9_site.four_slot o n Fb Q Rr c K7 Pr Test Bs) as (cr & mid & Run1 & RP & RN & Sl & Lg & I1 & A4 & X & Ej & Fn & Gs).
 fold ka k j d in RP,RN,Sl,Lg,I1,A4,X,Ej,Fn,Gs. fold h in Sl,I1,A4,X,Ej,Fn. fold a in A4,X,Ej,Fn. fold t in Sl.
 assert (K:3<=ka) by (clear - K7;lia). pose proof (four_valid _ _ _ Lg) as V. unfold largeExp in Lg.
 set (w:=lin3e222_pair.produced ka j d) in *.
 assert (Tt:1<=t) by (unfold t;clear;lia).
 assert (V1:valOKh ka (i0K ka+(a-2)) (t+1)) by (rewrite Ej;unfold t;replace (S (S d)+1) with (2+S d) by lia;apply V;lia).
 assert (Ex2:expOK (j+6) (t+2)) by (unfold expOK,t;lia).
 assert (Ex:expOK (i0K ka+(a-2)) (2+t)) by (rewrite Ej;unfold expOK in *;lia).
 pose proof Test as (_ & _ & _ & Bad).
 assert (Mp:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 assert (Y4:forall y,(0<=lin3e134_tok.expZ (j+4) y)%Z -> Yq ka (j+6) y=(256*Yq ka (j+4) y)%Z).
 { intros y Hy. replace (j+6) with (j+4+2) by lia. rewrite (lin3e134_tok.Yq_i2 ka K) by (unfold lin3e134_tok.expZ in *;lia). lia. }
 assert (Price:(2^pK ka<=1280*Yq ka (i0K ka+(a-2)) (2+t))%Z).
 { apply (lin3f01_enter.cross_fail ka (i0K ka+(a-2)) t K);[|exact Ex|].
   - rewrite Ej. replace (j+4+2) with (j+6) by lia. unfold t. apply V. lia.
   - rewrite Ej. replace (j+4+2) with (j+6) by lia. exact Bad. }
 pose proof (lin3e134_tok.Yq_j1 ka K (j+6) (1+t) ltac:(clear - Tt t;lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - A4 K7 Lg Tt a d j ka t;lia))) as B1.
 assert (Cp:(capK ka<=tokJ ka (i0K ka+(a-2)+2) (t+1))%Z).
 { rewrite Ej. replace (j+4+2) with (j+6) by lia.
   apply (proj2 (lin3e134_tok.cross_Y ka K (j+6) (t+1) ltac:(clear - Tt t;lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - A4 Ej K7 Lg Tt X a d h j ka t;lia)))).
   replace (2+t) with (S (1+t)) in Lo by lia. replace (t+1) with (1+t) by lia.
   pose proof (Y4 (2+t) ltac:(unfold lin3e134_tok.expZ,expOK in *;lia)) as Y5. rewrite Ej in Price. replace (S (1+t)) with (2+t) in * by lia. lia. }
 assert (Wn:lin3xw6_chain.headOK ka (tokJ ka (i0K ka+(a-2)+2) (t+2)) (firstn (S mm) (lin3e17_val.dtsN (PK ka))) bs Lf g) by (rewrite Ej;replace (j+4+2) with (j+6) by lia;exact (Win Ex2)).
 assert (N:2*S h+4<=cntA (S n) o) by (unfold h;clear - Room2;lia).
 rewrite Ej in Ex,Price,Cp,Wn,V1. replace (j+4+2) with (j+6) in Cp,Wn by lia.
 destruct (late_slot o mm bs Lf g n Fb h (j+4) t w (lin3f01_enter.olderRuns ka cr Rr) (pairBase ka o k+10) mid (PeanoNat.Nat.lt_le_incl _ _ K7) Tt I1 F Fn A4 X Ej N V1 Ex Price ltac:(fold ka;replace (j+4+2) with (j+6) by (clear - j;lia);exact Cp) Mb ltac:(fold ka;replace (j+4+2) with (j+6) by (clear - j;lia);exact Wn) Sl) as (dst & Run & End & Tu & Ser).
 fold ka in End,Ser. replace (j+4+2) with (j+6) in End by lia. fold T in End.
 exists dst,cr,w. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run)|]. split;[exact RP|]. split;[exact RN|]. split;[exact Gs|]. split;[exact End|]. split;[exact Tu|]. split;[exact Ser|].
 split;[exact A4|]. split;[exact X|]. split;[exact N|exact Ex2].
Qed.
End lin3yb2_site.

Module lin3yb3_site.
(* The upper band 75/16 < R <= 5 of CrossTwo and CrossFour, from the site to the trail behind the cascade, any origin of the pairs, any rear.
   gap_two      : the closing gap of CrossTwo is payable (lin3xv3_num.gapSizeR).
   two_tailH    : CrossTwo from the slot behind the crossing (lin3xw6c_cross.cross_tailA at pair k+1, index two on, rear = the older rows);  two_lineH from the line's shift;  two_pairH from the pair site of the three other routes.
   four_dropsH  : CrossFour from the shift (pair k+3, index six on, rear = the older word).
   Same shape of conclusion in all: markers vs, gap g, word, rear (dropsRearR), and the facts the reading asks for. *)
Import lin3r_rules lin3e221_loop lin3e35_kap lin3e36_res lin3e92_inv lin3e92_crossz lin3e83_law lin3e108_l1s lin3e37_lean lin3e9_unit lin3e137_cnt
 lin3e134_fast lin3e134_era lin3e368_origin lin3e451_pairs lin3e705_trail lin3e705_end lin3f01_tight lin3f01_trail lin3e134_tok lin3e134_pat
 lin3e108_l1b lin3e134_end lin3e478_ratio lin3e478_gen lin3e478_seed lin3e478_moves lin3b1_jump lin3e89_tokj lin3e93_sweep lin3e108_end lin3xe0_step
 lin3v09_head lin3xv8_fstep lin3xe0_trail lin3h05_origin lin3h94_tail lin3h94_fold lin3e787_stop lin3e227_relay lin3e223_place lin3e224_class
 lin3e308_test lin3ya9_ltrail lin3e221_place lin3e222_child lin3e222_pair lin3e223_cycle lin3e224_rear lin3e220_choice lin3e223_token lin3f01_site
 lin3e787_after lin3e787_pair lin3e787_site.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Notation prepared o n Q := (first_dateO o (level n)<=Q /\ 2*pairsO o (S Q)<=cntA (S n) o /\ 2*pairsO o Q+12<=cntA (S n) o /\ lin3e36_resK.fitsK (level n) (pairBase (level n) o (pairsO o Q)+10)).
Lemma gap_two ka i0 t0 j d s x : 3<=ka -> lin3e221_blocks.enables ka j d -> j=nextEight i0 -> d=twoExtra t0 -> lin3e224_rear.carryData ka i0 t0 s x -> lin3e223_cycle.gates ka i0 t0 ->
 (2*lin3e93_sweep.p4 (upperP ka)<=Z.of_nat (lowerGap ka j d (bigToken s x)))%Z -> lin3xv3_num.gapSizeR ka (lowerGap ka j d (bigToken s x)).
Proof. intros K One J D C A B. exact (lin3xu9_lift.gap_wide ka _ K (lin3xu9_site.gap_two ka i0 t0 j d s x K One J D C A B)). Qed.
Local Notation twoOut o n Fb Q Rr c gt := (let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S k) in let a:=trailIndexO ka o h in let t:=S d in
 exists vs g p rest Rt dst,gt c dst /\
  lin3xv3_num.dropsRearR ka vs g p rest Rt Rr /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*h+4<=cntA (S n) o /\ i0K ka+(a-2)=j+2 /\ expOK (i0K ka+(a-2)) (2+t) /\ (2^pK ka<=5*Yq ka (i0K ka+(a-2)) (2+t))%Z /\ (capK ka<=tokJ ka (i0K ka+(a-2)) (t+1))%Z /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) h a t (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst).
Theorem two_tailH o n Fb Q (Rr:list lin3b2_rle.run) s x c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in let w:=lowerGap ka j d (bigToken s x) in
 6<=ka -> first_dateO o ka<=Q -> 2*k+12<=cntA (S n) o -> lin3e36_resK.fitsK ka (pairBase ka o k+10) -> stopSpec ka j d CrossTwo ->
 (75*Yq ka (j+2) (2+S d)<16*2^pK ka)%Z ->
 lin3e224_rear.carryData ka (indexO o Q+8) (S (S (countO o Q))) s x -> lin3e223_cycle.gates ka (indexO o Q+8) (S (S (countO o Q))) -> (2*lin3e93_sweep.p4 (upperP ka)<=Z.of_nat w)%Z ->
 slot n o (S k) (S d) (Placed w) (lin3e96_ind.Lres (S n) Fb) (lin3b2_rle.den Rr 0inf) c ->
 twoOut o n Fb Q Rr c (fun a b=>a -[tm]->+ b).
Proof.
 intros ka k j d w K7 L Room2 F (One & Bad) Band C A Bound Sl. cbv zeta. fold ka k j d. set (h:=S (S k)). set (a:=trailIndexO ka o h). set (t:=S d).
 assert (K:3<=ka) by (clear - K7;lia). assert (Og:origin o<=1) by (destruct o;cbn [origin];(clear;lia)).
 assert (Lg:lin3e224_class.largeExp ka j d).
 { pose proof L as L'. apply correct_dateO in L'. unfold lin3e224_class.largeExp,j,d,nextEight,twoExtra,indexO,countO. lia. }
 pose proof (lin3e308_test.four_valid _ _ _ Lg) as V. unfold lin3e224_class.largeExp in Lg.
 set (a1:=trailIndexO ka o (S k)).
 assert (Fa:i0K ka+4<=firstIndex o (S k) /\ i0K ka+(a1-2)=j /\ i0K ka+(a-2)=j+2 /\ a1+1<=pairBase ka o k+10 /\ 3<=t).
 { pose proof L as L'. apply correct_dateO in L'. unfold a1,a,trailIndexO,pairBase,h,firstIndex,k,pairsO,j,nextEight,indexO,i0K,t,d,twoExtra.
   pose proof (Nat.Div0.mul_div_le ka 2). clear - H K7 L' Og ka. repeat split;lia. }
 destruct Fa as (I1 & E1 & E2 & Fn & T3).
 assert (Mp:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;(clear - ka;lia)).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;clear - Room2;lia).
 assert (Ex2:expOK (j+2) (2+t)) by (unfold expOK,t;lia).
 assert (V1:valOKh ka (i0K ka+(a1-2)) (t+1)) by (rewrite E1;unfold t;replace (S d+1) with (2+d) by (clear - d;lia);apply V;(clear - d j;lia)).
 assert (V2:valOKh ka (i0K ka+(a-2)) (t+2)) by (rewrite E2;unfold t;replace (S d+2) with (2+S d) by (clear - d;lia);apply V;(clear - d j;lia)).
 assert (P5:(2^pK ka<=5*Yq ka (j+2) (2+t))%Z).
 { pose proof (lin3e787_stop.crossing_amount ka (j+2) t K (V (j+2) t ltac:(unfold t;lia))) as Cr. unfold lin3e308_gate.amount in Cr.
   destruct (Z_lt_le_dec (5*Yq ka (j+2) (2+t)) (2^pK ka)) as [H|H];[exfalso;exact (Bad (proj2 Cr H))|exact H]. }
 pose proof (lin3e134_tok.Yq_j1 ka K (j+2) (1+t) ltac:(clear - T3 t;lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - K7 Lg T3 d j ka t;lia))) as B1.
 assert (Cp:(capK ka<=tokJ ka (j+2) (t+1))%Z).
 { apply (proj2 (lin3e134_tok.cross_Y ka K (j+2) (t+1) ltac:(clear - T3 t;lia) ltac:(unfold lin3e134_tok.expZ,expOK in *;(clear - E1 E2 K7 Lg T3 a a1 d j ka t;lia)))).
   change (2+S d) with (S (1+t)) in Band. replace (t+1) with (1+t) by lia. clear - B1 Band E1 E2 Mp a a1 j ka t;lia. }
 pose proof (gap_two ka _ _ j d s x K One eq_refl eq_refl C A Bound) as Gs. fold w in Gs.
 rewrite <-E2 in Ex2,P5,Cp. fold t in Band. rewrite <-E2 in Band.
 destruct (lin3xw6c_cross.cross_tailA o n Fb (S k) t w Rr c (pairBase ka o k+10) I1 F Fn T3 N V1 V2 Ex2 Band P5 Cp Gs Sl) as (vs & g & p & rest & Rt & dst & Run & _ & Rear & A4 & X & At).
 exists vs,g,p,rest,Rt,dst. split;[exact Run|]. split;[exact Rear|]. split;[exact A4|]. split;[exact X|]. split;[exact N|]. split;[exact E2|]. split;[exact Ex2|]. split;[exact P5|]. split;[exact Cp|exact At].
Qed.
Theorem two_lineH o n Fb Q (Rr:list lin3b2_rle.run) c :
 let ka:=level n in let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 6<=ka -> prepared o n Q -> stopSpec ka j d CrossTwo -> (75*Yq ka (j+2) (2+S d)<16*2^pK ka)%Z ->
 lin3i39_tail.beforeShiftO o n Fb Q (lin3b2_rle.den Rr 0inf) c -> twoOut o n Fb Q Rr c (fun a b=>a -[tm]->+ b).
Proof.
 intros ka j d K7 (L & Count & Room2 & F) Test Band Bs.
 destruct (lin3v20_cross2.cross_shift o n Fb Q Rr c L Count F (proj1 Test) Bs) as (c0 & Run & (A & s & x & C & Bound & Sl)).
 destruct (two_tailH o n Fb Q Rr s x c0 K7 L Room2 F Test Band C A Bound Sl) as (vs & g & p & rest & Rt & dst & Run2 & Q0).
 exists vs,g,p,rest,Rt,dst. split;[exact (progress_trans _ _ _ _ Run Run2)|exact Q0].
Qed.
Theorem two_pairH n q rear c :
 let ka:=level n in let j:=20+8*(q+2) in let d:=3+2*(q+2) in let h:=20+4*q in let a:=trailIndexO ka false h in let t:=S d in
 6<=ka -> q=lin3e699_guard.lastTurn ka -> stopSpec ka j d CrossTwo -> (75*Yq ka (j+2) (2+t)<16*2^pK ka)%Z ->
 lin3e787_pair.pairSite n q rear CrossTwo c ->
 exists vs g p rest Rt dst,c -[tm]->+ dst /\
  lin3xv3_num.dropsRearR ka vs g p rest Rt (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) /\
  4<=a /\ firstIndex false h=i0K ka+a /\ 2*h+4<=cntA (S n) false /\ i0K ka+(a-2)=j+2 /\ expOK (i0K ka+(a-2)) (2+t) /\ (2^pK ka<=5*Yq ka (i0K ka+(a-2)) (2+t))%Z /\ (capK ka<=tokJ ka (i0K ka+(a-2)) (t+1))%Z /\
  tailAtO false n (lin3e96_ind.Lres (S n) (lin3e91_chain.Fb1R (S n))) h a t (L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka j d h a t K7 Eq Test Band (A & s & x & C & Bound & After). fold ka in A,C,Bound,After.
 pose proof (lin3e700_space.room_to_cross n K7) as Room. fold ka in Room. rewrite <-Eq in Room.
 pose proof (lin3f01_site.last_room n K7) as Cnt. fold ka in Cnt. rewrite <-Eq in Cnt.
 destruct (lin3f01_site.turn_facts n q Room) as (K & J & _ & _ & F & _). fold ka in K,J,F.
 pose proof (proj1 Room) as L. fold ka in L.
 cbv beta iota zeta delta [lin3e787_after.afterFirst] in After. fold ka in After.
 assert (Ej:nextEight (indexO false q+8)=j) by (unfold nextEight,indexO,j;cbn [origin];lia).
 assert (Ed:twoExtra (S (S (countO false q)))=d) by (unfold twoExtra,countO,d;cbn [origin];lia).
 assert (Ej2:firstIndex false (18+4*q)=j) by (unfold j,firstIndex;cbn [origin];lia).
 pose proof (two_tailH false n (lin3e91_chain.Fb1R (S n)) q (lin3e20_zone.trailRuns (lin3e712_rest.previousGaps ka q) rear) s x c) as W.
 cbv zeta in W. fold ka in W. rewrite Ej,Ed in W. change (S (S (pairsO false q))) with h in W. change (pairsO false q) with (18+4*q) in W. rewrite Ej2 in Bound,After.
 exact (W K7 ltac:(exact L) Cnt F Test Band C A Bound After).
Qed.
Theorem four_dropsH o n Fb Q Rr c :
 let ka:=level n in let k:=pairsO o Q in
 let j:=nextEight (indexO o Q+8) in let d:=twoExtra (S (S (countO o Q))) in
 let h:=S (S (S (S k))) in let a:=trailIndexO ka o h in let t:=S (S d) in
 7<=ka -> prepared o n Q -> stopSpec ka j d CrossFour ->
 (75*Yq ka (j+6) (2+t)<16*2^pK ka)%Z -> (2^pK ka<=5*Yq ka (j+6) (2+t))%Z -> lin3i39_tail.beforeShiftO o n Fb Q (lin3b2_rle.den Rr 0inf) c ->
 exists vs g p rest Rt cr dst,c -[tm]->+ dst /\
  lin3xv3_num.dropsRearR ka vs g p rest Rt (lin3f01_enter.olderRuns ka cr Rr) /\
  lin3f15_child.rearPrice ka cr /\ lin3e105_skel.rN (N.of_nat cr-lin3e51_wakef.bneed (2*PK ka+3))=3 /\
  4<=a /\ firstIndex o h=i0K ka+a /\ 2*h+4<=cntA (S n) o /\ i0K ka+(a-2)=j+6 /\ expOK (i0K ka+(a-2)) (2+t) /\ (capK ka<=tokJ ka (i0K ka+(a-2)) (t+1))%Z /\
  tailAtO o n (lin3e96_ind.Lres (S n) Fb) h a t (lin3e37_lean.L6K ka) (lin3e20_zone.trailRuns (vs++[g]) Rt) dst.
Proof.
 intros ka k j d h a t K7 Pr Test Bd1 Bd2 Bs.
 destruct (lin3ya9_site.four_slot o n Fb Q Rr c K7 Pr Test Bs) as (cr & mid & Run1 & RP & RN & Sl & Lg & I1 & A1 & X1 & E1 & Fn & Gs).
 fold ka k j d in RP,RN,Sl,Lg,I1,A1,X1,E1,Fn,Gs. set (h0:=S (S (S k))) in *. set (a1:=trailIndexO ka o h0) in *.
 destruct Pr as (_ & _ & Room2 & F). fold ka k in F. fold k in Room2.
 assert (K:3<=ka) by lia. pose proof (lin3e308_test.four_valid _ _ _ Lg) as V. unfold lin3e224_class.largeExp in Lg.
 assert (Ej2:i0K ka+(a-2)=j+6).
 { clear - E1 I1 A1 X1. unfold a,a1,h,trailIndexO,pairBase,firstIndex,h0 in *. lia. }
 assert (Fn1:a1+1<=pairBase ka o k+10) by (clear - I1;unfold a1,trailIndexO,pairBase,h0,firstIndex in *;lia).
 assert (Mp:(0<2^pK ka)%Z) by (apply Z.pow_pos_nonneg;unfold pK;(clear - ka;lia)).
 assert (N:2*h+4<=cntA (S n) o) by (unfold h;clear - Room2;lia).
 assert (Ex2:expOK (j+6) (2+t)) by (unfold expOK,t;(clear - A1 K7 Lg a1 d j ka;lia)).
 assert (V1:valOKh ka (i0K ka+(a1-2)) (t+1)) by (rewrite E1;unfold t;replace (S (S d)+1) with (2+S d) by lia;apply V;lia).
 assert (V2:valOKh ka (j+6) (t+2)) by (unfold t;replace (S (S d)+2) with (2+S (S d)) by (clear - d;lia);apply V;(clear - d j;lia)).
 pose proof (lin3e134_tok.Yq_j1 ka K (j+6) (S (2+d)) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - A1 K7 Lg a1 d j ka;lia))) as B1.
 assert (Cp:(capK ka<=tokJ ka (j+6) (t+1))%Z).
 { unfold t in *. replace (S (S d)+1) with (S (2+d)) by lia. apply (proj2 (lin3e134_tok.cross_Y ka K (j+6) (S (2+d)) ltac:(clear - d;lia) ltac:(unfold lin3e134_tok.expZ;(clear - A1 E1 Ej2 K7 Lg X1 a a1 d h0 j ka t;lia)))).
   replace (2+S (S d)) with (S (S (2+d))) in Bd1,Bd2 by lia. lia. }
 rewrite <-Ej2 in V2,Ex2,Bd1,Bd2,Cp.
 destruct (lin3xw6c_cross.cross_tailA o n Fb h0 t _ (lin3f01_enter.olderRuns ka cr Rr) mid (pairBase ka o k+10) I1 F Fn1 ltac:(unfold t,d,twoExtra;lia) N V1 V2 Ex2 Bd1 Bd2 Cp Gs Sl)
  as (vs & g & p & rest & Rt & dst & Run & _ & Rear & A4 & X & At).
 exists vs. exists g. exists p. exists rest. exists Rt. exists cr. exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run)|]. split;[exact Rear|]. split;[exact RP|]. split;[exact RN|]. split;[exact A4|]. split;[exact X|]. split;[exact N|]. split;[exact Ej2|]. split;[exact Ex2|]. split;[exact Cp|exact At].
Qed.
End lin3yb3_site.
