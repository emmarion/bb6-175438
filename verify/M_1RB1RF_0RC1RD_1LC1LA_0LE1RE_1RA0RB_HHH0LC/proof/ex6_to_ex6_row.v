(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import c7_to_e531_head e15_to_e17_bval e225_to_e226_exit e22_to_e57_ev e237_to_xx0_contact e270_land_to_land e270_to_e615_leaf
 e28_to_e28_merge e35_to_e702_origin e37_to_e127_toti e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e424_to_e580_sound e481_to_e597_fixed
 e482_to_e575_prices e508_to_e510_size e516_to_e581_gate e9_to_e16_pi h17_to_x17_mark.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h41_class.
Import Zpow_facts lin3e35_kap lin3e41_tow lin3e39_inst lin3e9_inv lin3e27_geo lin3e516_digit lin3e42_fast lin3h32_line lin3e267_class lin3e267_law Znumtheory.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kapT.
Lemma lam_four i : (4 | lamT i).
Proof.
 induction i as [|i IH].
 - exists 17079353344. reflexivity.
 - cbn [lamT]. destruct IH as [q E]. rewrite E. unfold lamNext. exists (q*muL (q*4)*(q*4*muL (q*4))). rewrite Z.pow_2_r. generalize (muL (q*4)). intro m. ring.
Qed.
Local Opaque lamT.
Lemma tower_coprime i : rel_prime 4 (15*(lamT i-1)).
Proof.
 destruct (lam_four i) as [q E]. rewrite E.
 apply bezout_rel_prime. apply (Bezout_intro _ _ _ (4-15*q) 1). ring.
Qed.
Theorem upper_class ka i cl h0 kc jc kk j W c v :
 (3<=ka)%nat -> (2*S j<=PbK ka)%nat -> (mZ j | 15*W) ->
 massG (lin3e267_class.descriptor ka i cl h0 kc jc kk) W c v -> v mod mZ j=residue ka j i.
Proof.
 intros K J DW M.
 assert (HR:(kapT ka (S i)+(lamT (S i)-1)*residue ka j i) mod mZ j=0).
 { unfold residue. apply lin3e39_inst.res_modc;[apply mZ_pos|]. exact (lin3e39_inst.res_tower ka j (S i) K J). }
 pose proof (lin3e516_digit.class_divides j _ _ (residue ka j i) v HR (tower_coprime (S i))) as CD.
 assert (E:residue ka j i mod mZ j=residue ka j i) by (unfold residue;apply Z.mod_mod;pose proof (mZ_pos j);lia).
 rewrite E in CD. apply (proj2 CD). unfold massG in M. cbn [dlam dkap lin3e267_class.descriptor] in M. rewrite M.
 destruct DW as [q Q]. exists (c*q). replace (15*(c*W)) with (c*(15*W)) by ring. rewrite Q. ring.
Qed.
End lin3h41_class.

Module lin3h51_adm.
Import Znumtheory Zpow_facts lin3e39_ncfz lin3e267_class lin3e270_range.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation span := lin3e270_range.span.
Definition towerD ka i a b w := descriptor ka i ucb3 (span ka i) a b w.
End lin3h51_adm.

Module lin3h41_ok.
Import Znumtheory Zpow_facts lin3e41_tow lin3e39_inst lin3e9_inv lin3h32_line.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma ok_class d r : LvD d -> dent d=false -> dk0 d=dh d -> (4<=dP d)%nat ->
 dlo d<=r<=dM d -> r mod mZ (dh d)=dc d -> okG d r.
Proof.
 destruct d as [cl P h c l k lo M ent k0 D kc jc kk]. cbn [dent dk0 dh dP dlo dM dc].
 intros L -> -> H X R. unfold LvD in L. cbn [dcl dP dh dc dlam dkap dlo dM dent dk0 dD0] in L.
 split;[exact X|]. exact (lin3e522_pattern.class_tests P r L X R).
Qed.
End lin3h41_ok.

Module lin3ex6_row.
Import Zpow_facts lin3e35_mwin lin3k_phi lin3e23_seq lin3e35_kap lin3e35_hcr lin3e9_unit lin3b1_jump lin3s7_blk lin3e93_sweep lin3e41_tow lin3e9_inv
 lin3e27_geo lin3e38_sz lin3e15_ucls lin3e39_ncfz lin3h32_line lin3e229_hit lin3e267_law Znumtheory lin3h41_class lin3ex6_clear lin3e40_reg lin3e580_sound
 lin3e581_range lin3e581_paid lin3r20_jumpc lin3e15_cross lin3e40_w3 lin3e40_x lin3e40_w4 lin3e38_lvl lin3e39_inst lin3e508_dist lin3e267_class lin3e269_low
 lin3e269_middle lin3e269_high lin3e269_suffix lin3e270_range.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation okG := lin3h32_line.okG.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation residue := lin3e267_law.residue.
Local Notation sizeAt := lin3e270_range.sizeAt.
Local Opaque kapT lamT.
Definition waved ka i h M B := (mZ h | M+(lamT (S i)-1)*wave ka B).
Local Opaque PL AP target mZ LpN.
Lemma room_level ka t r : (4<=ka)%nat -> (t<=ka)%nat -> 1048576*Z.of_nat r<=p4 t -> (12<=t<=r)%nat ->
 (2*S (ka+r+1)<=PbK ka)%nat /\ (ka+r+1<=PL ka 2)%nat /\ (3*(ka+r)+3<=PL ka 2)%nat.
Proof.
 intros K T R H. pose proof (P3_u ka ltac:(lia)) as P. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in P,L.
 pose proof (quad_le t ka T) as Q. pose proof (lin3e510_spans.scale_bound ka ltac:(lia)) as S0. unfold PbK,P0K. lia.
Qed.
Lemma word_from X j0 n : (j0<=n)%nat -> (exists s,okGS (lowW X j0)=Some (LpN j0,s) /\ strong (lowW X j0) s) ->
 (forall j,(j0<j<=n)%nat -> clearance (Z.of_N X) j) -> exists s,okGS (lowW X n)=Some (LpN n,s) /\ strong (lowW X n) s.
Proof.
 intros L Base C. induction L as [|n L IH];[exact Base|].
 destruct (IH ltac:(intros;apply C;lia)) as (s & E & Q).
 pose proof (clear_low X (S n) (C (S n) ltac:(lia))) as H. pose proof (NF_lowW X (S n)) as G.
 replace (LpN n) with (LpN (length (lowW X n))) in E by (rewrite lin3r20_jumpc.lowW_length;reflexivity).
 cbn [lowW] in H,G |- *. pose proof (Forall_inv G) as G1. cbv beta in G1.
 destruct (safe_prepend _ (lowW X n) s G1 H E Q) as (u & U & V). exists u. split;[|exact V].
 rewrite U. cbn [length]. rewrite lin3r20_jumpc.lowW_length. reflexivity.
Qed.
Lemma word_none X : exists s,okGS (lowW X 0)=Some (LpN 0,s) /\ strong (lowW X 0) s.
Proof. exists 0%N. split;[reflexivity|vm_compute;discriminate]. Qed.
Lemma second_clear ka a d j : (4<=ka)%nat -> (a=1 /\ d=16 \/ shape a d) -> (6<=j)%nat -> (S j<=ka)%nat -> clearance (a*target ka 2+d) j.
Proof.
 intros K W J L n H.
 assert (Sa:1<=a<=16 /\ 0<=d<=80 /\ ~(3|a)).
 { assert (N3:forall y,(y=1\/y=4\/y=16) -> ~(3|y)) by (intros y Y [q Q];lia). unfold shape in W.
   destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]];(split;[lia|split;[lia|apply N3;lia]]). }
 destruct (le_dec j 100) as [J1|J1].
 - destruct (lin3e581_low.target_tail ka 2 ltac:(lia) (le_n _)) as [q [r [E R]]].
   assert (R2:exists z,target ka 2=4096*z+3512).
   { pose proof (target_value ka 2 ltac:(lia)) as TV. destruct (powZ_div 4 ka 6 ltac:(lia)) as [b B0]. change (powZ 4 6) with 4096 in B0. change (powZ 10 2) with 100 in TV.
     exists ((target ka 2-3512)/4096). lia. }
   destruct R2 as [z Z0]. destruct (width_div 5 j ltac:(lia)) as [k E5]. change (mZ 5) with 4096 in E5. rewrite Z0,E5,Z.mul_assoc in H |- *.
   unfold shape in W. destruct W as [[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]];(clear - E H J1 R Z0; lia).
 - pose proof (target_value ka 2 ltac:(lia)) as TV. change (powZ 4 ka) with (4^Z.of_nat ka) in TV. change (powZ 10 2) with 100 in TV. rewrite <-p4_eq in TV.
   rewrite mZ_p4 in *. pose proof (p4_split (S j) ka L) as E. set (q:=p4 (S j)) in *. set (u:=p4 (ka-S j)) in *.
   pose proof (lin3e510_spans.scale_bound (S j) ltac:(lia)) as Q1. pose proof (quad_le 20 (S j) ltac:(lia)) as Q2. change (p4 20) with 1099511627776 in Q2. fold q in Q1,Q2.
   destruct Sa as (A1 & D1 & N3).
   enough (X:4*Z.of_nat j+4<=n*q-(a*target ka 2+d)) by (clear - X;lia).
   apply (gap_core (n*q-(a*target ka 2+d)) (a*387960+9*d) q (9*n-1920000*a*u) 6300000).
   + clear - H. lia.
   + transitivity (9*n*q-a*(9*target ka 2+40)+a*388000);[ring|]. rewrite TV,E. ring.
   + intros [y Y]. apply N3. exists (a-(y-d-43106*a)). lia.
   + clear - A1 D1 Q2. lia.
   + clear - A1 D1. lia.
   + clear - Q1 Q2 A1 D1. lia.
   + clear - Q2. lia.
Qed.
Lemma class_of ka i h B M v : (3<=ka)%nat -> (2*S h<=PbK ka)%nat -> waved ka i h M B -> vL (lamT (S i)) (kapT ka (S i)) v=M ->
 (mZ h | v-residue ka h i+wave ka B).
Proof.
 intros K H1 W E.
 assert (HR:(kapT ka (S i)+(lamT (S i)-1)*residue ka h i) mod mZ h=0).
 { unfold residue. apply lin3e39_inst.res_modc;[apply mZ_pos|]. exact (lin3e39_inst.res_tower ka h (S i) K H1). }
 apply Z.mod_divide in HR;[|pose proof (mZ_pos h);lia].
 pose proof (Z.divide_sub_r _ _ _ W HR) as D. unfold vL in E. rewrite <-E in D.
 apply (Gauss _ (lamT (S i)-1)).
 - destruct D as [q Q]. exists q. rewrite <-Q. clear. generalize (lamT (S i)),(kapT ka (S i)),(residue ka h i),(wave ka B). intros. ring.
 - rewrite mZ_p4,p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|].
   apply (rel_prime_div (15*(lamT (S i)-1)) 4);[|apply Z.divide_factor_r].
   apply rel_prime_sym. exact (tower_coprime (S i)).
Qed.
Lemma lowW_low a b k : (b<4)%N -> lowW (4*a+b) k=lowW (4*a) k.
Proof.
 intro H. induction k as [|k IH];[reflexivity|]. cbn [lowW]. rewrite IH. do 2 f_equal.
 rewrite Nat2N.inj_succ,N.pow_succ_r',<-!N.Div0.div_div. do 2 f_equal.
 rewrite (N.mul_comm 4 a),N.div_mul,N.div_add_l,(N.div_small b 4 H) by lia. lia.
Qed.
Lemma lowW_quot x y k : (x/4=y/4)%N -> lowW x k=lowW y k.
Proof.
 intro H. rewrite (N.div_mod x 4),(N.div_mod y 4) by lia. rewrite H. rewrite !lowW_low by (apply N.mod_lt;lia). reflexivity.
Qed.
Lemma swap_end z k v w l s : lin3e503_base.more (okGS v) (okGS w) -> okGS (lowW z k++v)=Some (l,s) -> exists m u,okGS (lowW z k++w)=Some (m,u) /\ (s<=u)%N.
Proof.
 intros H E. pose proof (lin3e503_base.more_nf _ _ _ (lin3r20_jumpc.NF_lowW z k) H) as Q.
 rewrite E in Q. destruct (okGS (lowW z k++w)) as [[m u]|];[|contradiction].
 exists m,u. split;[reflexivity|exact (proj2 Q)].
Qed.
Lemma strong_room Y n s : strong (lowW Y n) s -> (4^N.of_nat (S n)<=3*s+Y+4*N.of_nat n+4)%N.
Proof.
 unfold strong. rewrite lin3r20_jumpc.lowW_length. intro H. pose proof (Tv_lowW Y n) as T.
 pose proof (N.Div0.mod_le Y (4^N.of_nat (S n))). lia.
Qed.
Section Own.
Variables ka i t r : nat.
Variable B : Z.
Hypothesis K : (4<=ka)%nat.
Hypothesis I0 : (2<=i)%nat.
Hypothesis TK : (t<=ka)%nat.
Hypothesis F : fits i t r B.
Hypothesis Ti : (2*i+10<=t)%nat.
Let h := (ka+r-1)%nat.
Let P := sizeAt ka i.
Lemma tr : (12<=t<=r)%nat. Proof. exact (proj1 F). Qed.
Lemma sh : S h=(ka+r)%nat. Proof. pose proof tr. unfold h. lia. Qed.
Lemma h_big : (2*S h<=PbK ka)%nat /\ (h<=PL ka 2)%nat /\ (2*h+h+2<=P)%nat /\ (6<=h)%nat.
Proof.
 pose proof tr as Tr. destruct F as (_ & _ & _ & _ & Rt & _). destruct (room_level ka t r K TK Rt Tr) as (X & Y & Z0).
 pose proof (sizes_grow ka i) as G. unfold P,sizeAt,h. lia.
Qed.
Lemma wave_pos : 0<wave ka B.
Proof. destruct F as (_ & B1 & _). unfold wave. pose proof (quad_pos ka). apply Z.mul_pos_pos;lia. Qed.
Lemma wave_div n : (n<=t)%nat -> (p4 n | wave ka B).
Proof.
 intro N. destruct F as (_ & _ & D & _). unfold wave. apply Z.divide_mul_r. apply (Z.divide_trans _ (p4 t));[|exact D].
 rewrite (p4_split n t N). apply Z.divide_factor_l.
Qed.
Lemma powZ_p4 n : powZ 4 n=p4 n. Proof. rewrite p4_eq. reflexivity. Qed.
Lemma h_size : 4*(8*Z.of_nat P+11)<=p4 h.
Proof.
 pose proof (in_range ka i ltac:(lia)) as (_ & A & _). rewrite powZ_p4 in A. fold P in A.
 pose proof (quad_le (S (span ka i)) h ltac:(unfold span,h;pose proof tr;lia)) as Q. rewrite quad_step in Q. lia.
Qed.
Lemma target_pos : 24<=target ka i.
Proof. exact (proj1 (proj2 (proj2 (in_range ka i ltac:(lia))))). Qed.
Lemma amount_size : 128*(target ka i+wave ka B)+400<=p4 (S h).
Proof.
 pose proof (target_value ka i ltac:(lia)) as TV. change (powZ 4 ka) with (4^Z.of_nat ka) in TV. rewrite <-p4_eq in TV.
 rewrite sh,quad_plus. destruct F as (Tr & B1 & _ & Br & Rt & It). pose proof (quad_le t r ltac:(lia)) as Q.
 pose proof (ten_pos i) as T1. set (tau:=powZ 10 i) in *. unfold wave.
 pose proof (quad_pos ka) as A. set (a:=p4 ka) in *.
 assert (X1:a*(524288*tau+524288*B)<=a*p4 r) by (apply Z.mul_le_mono_nonneg_l;lia).
 assert (X2:tau<=a*tau) by (pose proof (Z.mul_le_mono_nonneg_r 1 a tau ltac:(lia) ltac:(lia));lia).
 assert (X3:B<=a*B) by (pose proof (Z.mul_le_mono_nonneg_r 1 a B ltac:(lia) ltac:(lia));lia).
 replace (tau*(19200*a+3880)) with (19200*(a*tau)+3880*tau) in TV by ring.
 replace (a*(524288*tau+524288*B)) with (524288*(a*tau)+524288*(a*B)) in X1 by ring.
 replace ((87+30*a)*B) with (87*B+30*(a*B)) by ring. lia.
Qed.
Lemma own_amount M v : waved ka i h M B -> vL (lamT (S i)) (kapT ka (S i)) v=M ->
 v mod 4=3 /\ exists q, AP P-(v-3)=target ka i+wave ka B+q*mZ h.
Proof.
 intros W E. destruct h_big as (H1 & H2 & _). destruct (class_of ka i h B M v ltac:(lia) H1 W E) as [q Q].
 destruct (small_residue ka h i ltac:(lia) H1 H2) as [w S0]. change (AP (PL ka (S (S i)))) with (AP P) in S0. split.
 - assert (R:residue ka h i mod 4=3) by (unfold residue;rewrite mod_mZ_4;exact (cT_mod4 ka ltac:(lia) _)).
   destruct (wave_div 1 ltac:(pose proof tr;lia)) as [x X]. change (p4 1) with 4 in X.
   assert (Z0:exists y,mZ h=4*y) by (exists (p4 h);rewrite mZ_p4,quad_step;ring). destruct Z0 as [y Y].
   pose proof (Z.div_mod (residue ka h i) 4 ltac:(lia)) as D. rewrite R in D.
   symmetry. apply (Z.mod_unique _ _ (residue ka h i/4-x+q*y));[lia|]. rewrite X in Q. rewrite Y in Q. lia.
 - exists (w-q). rewrite Z.mul_sub_distr_r,<-Q. lia.
Qed.
Let X := Z.to_N (target ka i+wave ka B).
Lemma X_eq : Z.of_N X=target ka i+wave ka B.
Proof. unfold X. rewrite Z2N.id;[reflexivity|]. pose proof target_pos. pose proof wave_pos. lia. Qed.
Lemma X_mod : i=2%nat -> (exists q,X=4096*q+3512)%N.
Proof.
 intro E. pose proof (target_value ka 2 ltac:(lia)) as TV. destruct (powZ_div 4 ka 6 ltac:(lia)) as [b B0]. change (powZ 4 6) with 4096 in B0. change (powZ 10 2) with 100 in TV.
 destruct (wave_div 6 ltac:(pose proof tr;lia)) as [w W]. change (p4 6) with 4096 in W. pose proof X_eq as X0. rewrite E,W in X0.
 exists (Z.to_N ((Z.of_N X-3512)/4096)). apply N2Z.inj. rewrite N2Z.inj_add,N2Z.inj_mul.
 assert (Q:Z.of_N X=4096*((Z.of_N X-3512)/4096)+3512) by lia. pose proof (N2Z.is_nonneg X). rewrite Z2N.id by (clear - B0 E H Q TK TV Ti X X0;lia). exact Q.
Qed.
Lemma amount_word a d Y n : (i=2%nat /\ (a=1 /\ d=16) \/ i=2%nat /\ shape a d /\ a<>1 \/ (3<=i)%nat /\ shape a d) ->
 Z.of_N Y=a*target ka i+d+a*wave ka B -> (n<=S h)%nat -> (5<=n)%nat ->
 exists s,okGS (lowW Y n)=Some (LpN n,s) /\ strong (lowW Y n) s.
Proof.
 intros W E N N5.
 assert (A3:signs a d a /\ ~(3|a)).
 { assert (N3:forall y,(y=1\/y=4\/y=16) -> ~(3|y)) by (intros y Z0 [q Q];lia). unfold shape in W. split;[left;(clear - TK Ti W;lia)|apply N3;(clear - TK Ti W;lia)]. }
 destruct A3 as (Sg & A3). pose proof sh as Sh0.
 destruct (le_dec 3 i) as [I3|I3].
 - assert (W':shape a d) by (destruct W as [W|[W|W]];[lia|lia|exact (proj2 W)]).
   apply (word_from Y 0 n ltac:(lia) (word_none Y)). intros j J. rewrite E.
   apply (own_clear ka i t r B a d a j ltac:(clear - K;lia) TK F Sg A3 ltac:(clear - K N J;lia)). intro T.
   exact (all_clear ka i a d j ltac:(lia) I3 W' ltac:(lia)).
 - assert (E2:i=2%nat) by lia. destruct (X_mod E2) as [q Q].
   assert (W':a=1 /\ d=16 \/ shape a d) by (destruct W as [W|[W|W]];[left;exact (proj2 W)|right;exact (proj1 (proj2 W))|lia]).
   apply (word_from Y 5 n N5).
   + assert (M:exists c,(Y mod 4096=c)%N /\ (c=3528 \/ c=1768 \/ c=1780 \/ c=3024)%N).
     { unfold shape in W. destruct W as [(_ & -> & ->)|[(_ & [[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]] & Ne)|W]];[exists 3528%N|(clear - Ne;lia)|exists 1768%N|exists 1780%N|exists 3024%N|(clear - E2 W;lia)];split;try tauto;symmetry.
       - apply (N.mod_unique _ _ q);lia.
       - apply (N.mod_unique _ _ (4*q+3));lia.
       - apply (N.mod_unique _ _ (4*q+3));lia.
       - apply (N.mod_unique _ _ (16*q+13));lia. }
     destruct M as (c & M & Cc). rewrite (lowW_mod Y 5). change (lin3e23_seq.p4 6) with 4096%N. rewrite M.
Local Transparent LpN.
destruct Cc as [-> | [-> | [-> | ->]]].
     * eexists. split;[vm_compute;reflexivity|vm_compute;discriminate].
     * eexists. split;[vm_compute;reflexivity|vm_compute;discriminate].
     * eexists. split;[vm_compute;reflexivity|vm_compute;discriminate].
     * eexists. split;[vm_compute;reflexivity|vm_compute;discriminate].
   + intros j J. rewrite E. apply (own_clear ka i t r B a d a j ltac:(clear - E2 K;lia) TK F Sg A3 ltac:(clear - E2 J N Q Sh0 TK Ti W X h;lia)). intro T. rewrite E2. exact (second_clear ka a d j K W' ltac:(lia) ltac:(lia)).
Qed.
Lemma nat_size : (4*(8*N.of_nat P+11)<=4^N.of_nat h /\ 128*X+400<=4^N.of_nat (S h))%N.
Proof.
 pose proof h_size as A. pose proof amount_size as D. pose proof X_eq as E. rewrite <-E in D.
 split;apply N2Z.inj_le;rewrite lin3e481_width.radix_Z;lia.
Qed.
Lemma X_sixteen : (X mod 4=0 /\ (X/4) mod 4=2)%N.
Proof.
 destruct (le_dec 3 i) as [I3|I3].
 - destruct (target_suffix ka i I3) as [q Q]. destruct (wave_div 3 ltac:(pose proof tr;lia)) as [w W]. change (p4 3) with 64 in W.
   pose proof X_eq as E. rewrite Q,W in E.
   assert (X=64*Z.to_N (q+w)+24)%N by lia. split;[symmetry;apply (N.mod_unique _ _ (16*Z.to_N (q+w)+6));lia|].
   replace (X/4)%N with (16*Z.to_N (q+w)+6)%N by (apply (N.div_unique _ _ _ 0);lia).
   symmetry. apply (N.mod_unique _ _ (4*Z.to_N (q+w)+1));lia.
 - destruct (X_mod ltac:(lia)) as [q Q]. split;[symmetry;apply (N.mod_unique _ _ (1024*q+878));lia|].
   replace (X/4)%N with (1024*q+878)%N by (apply (N.div_unique _ _ _ 0);lia). symmetry. apply (N.mod_unique _ _ (256*q+219));lia.
Qed.
Variables (M v:Z).
Hypothesis W : waved ka i h M B.
Hypothesis E : vL (lamT (S i)) (kapT ka (S i)) v=M.
Let c := v mod mZ h.
Lemma c_three : c mod 4=3.
Proof. unfold c. rewrite mod_mZ_4. exact (proj1 (own_amount M v W E)). Qed.
Lemma c_amount : exists q,AP P-(c-3)=target ka i+wave ka B+q*mZ h.
Proof.
 destruct (proj2 (own_amount M v W E)) as [q Q]. pose proof (Z.div_mod v (mZ h) ltac:(pose proof (mZ_pos h);lia)) as D. fold c in D.
 exists (q+v/mZ h). rewrite Z.mul_add_distr_r,(Z.mul_comm (v/mZ h)). clear - Q;lia.
Qed.
Lemma land_high : (3<=i)%nat -> WokG (AP P) ucb3 P h c=true.
Proof.
 intro I3. destruct h_big as (_ & _ & H3 & H5). destruct nat_size as (S1 & S2). destruct X_sixteen as (R0 & R1). pose proof c_three as C3. destruct c_amount as [q Q].
 assert (T:WokG (AP P) ucb3 P h c=WokG (Z.of_N X) ucb3 P h 3).
 { unfold WokG. rewrite C3. change (3 mod 4) with 3. replace (AP P+uD ucb3-(c-3)) with (Z.of_N X+uD ucb3-(3-3)+q*mZ h) by (rewrite X_eq;(clear - P Q c h; lia)).
   rewrite Z_mod_plus_full. reflexivity. }
 rewrite T. pose proof (lin3s7_blk.pow4_S h) as Pw.
 destruct (amount_word 1 0 X h ltac:(right;right;split;[exact I3|left;split;reflexivity]) ltac:(rewrite X_eq;ring) ltac:(clear - h;lia) ltac:(clear - H5 h;lia)) as (s & A1 & A2).
 destruct (amount_word 4 8 (4*X+8) (S h) ltac:(right;right;split;[exact I3|right;left;split;reflexivity]) ltac:(rewrite N2Z.inj_add,N2Z.inj_mul,X_eq;ring) ltac:(clear - h;lia) ltac:(clear - H5 h;lia)) as (u & A3 & A4).
 apply (lin3e270_land.short_word X P h ltac:((clear - H5 h; lia)) H3 ltac:((clear - H3 H5 I3 P Pw S1 S2 TK Ti X h; lia)) ltac:((clear - H3 H5 I3 P Pw S1 S2 TK Ti X h; lia)) R0 R1).
 - exists s. exact (conj A1 (strong_room _ _ _ A2)).
 - exists u. exact (conj A3 (strong_room _ _ _ A4)).
Qed.
Lemma land_four : i=2%nat -> WokG (AP P) ucf3A P h c=true.
Proof.
 intro I2. destruct h_big as (_ & _ & H3 & H5). destruct nat_size as (S1 & S2). pose proof c_three as C3. destruct c_amount as [q Q]. destruct (X_mod I2) as [z Z0].
 pose proof (lin3s7_blk.pow4_S h) as Pw.
 destruct (amount_word 1 16 (X+16) h ltac:(left;split;[exact I2|split;reflexivity]) ltac:(rewrite N2Z.inj_add,X_eq;change (Z.of_N 16) with 16;ring) ltac:(lia) ltac:(lia)) as (s & A1 & A2).
 destruct (amount_word 4 8 (4*X+8) (S h) ltac:(right;left;split;[exact I2|split;[right;left;split;reflexivity|(clear;lia)]]) ltac:(rewrite N2Z.inj_add,N2Z.inj_mul,X_eq;ring) ltac:(clear - h;lia) ltac:(clear - H5 h;lia)) as (u & A3 & A4).
 apply strong_room in A2,A4. rewrite (lin3s7_blk.pow4_S (S h)) in A4.
 set (k:=(h-3)%nat). set (y:=((X+16)/64)%N).
 assert (E1:lowW (X+16) h=lowW y k++[lin3k_phi.pA;pD;pB]).
 { replace h with (k+3)%nat by (unfold k;(clear - C3 H5 I2 TK Ti X Z0 c h;lia)). rewrite lowW_app. f_equal. rewrite (lowW_mod _ 3).
   replace ((X+16) mod lin3e23_seq.p4 4)%N with 200%N;[reflexivity|]. change (lin3e23_seq.p4 4) with 256%N. apply (N.mod_unique _ _ (16*z+13));(first [clear - C3 H5 I2 TK Ti X Z0 c h; lia | clear; lia | lia]). }
 assert (E2:lowW (4*X+8) (S h)=lowW y k++[pB;lin3k_phi.pA;pB;pB]).
 { replace (S h) with (k+4)%nat by (unfold k;(clear - C3 H5 I2 TK Ti X Z0 c h;lia)). rewrite lowW_app. f_equal.
   - apply lowW_quot. unfold y. change (4^N.of_nat 4)%N with 256%N. rewrite !N.Div0.div_div. rewrite Z0.
     rewrite <-(N.div_unique (4*(4096*z+3512)+8) (256*4) (16*z+13) 744) by (clear;lia). apply (N.div_unique _ _ _ 200);(clear;lia).
   - rewrite (lowW_mod _ 4). replace ((4*X+8) mod lin3e23_seq.p4 5)%N with 744%N;[reflexivity|]. change (lin3e23_seq.p4 5) with 1024%N. apply (N.mod_unique _ _ (16*z+13));(first [clear - C3 H5 I2 TK Ti X Z0 c h; lia | clear; lia | lia]). }
 rewrite E1 in A1. rewrite E2 in A3.
 destruct (swap_end y k [lin3k_phi.pA;pD;pB] [lin3k_phi.pA;pDp;pB] _ _ ltac:(vm_compute;split;discriminate) A1) as (m & s' & B1 & B2).
 assert (V:Tv (lowW (X+16) h)=(X+16)%N) by (apply lin3e270_words.full_value;[symmetry;apply (N.mod_unique _ _ (1024*z+882));(first [clear - C3 H5 I2 TK Ti X Z0 c h; lia | clear; lia | lia])|(clear - H3 H5 I2 P Pw S1 S2 TK Ti X h; lia)]).
 refine (WokG_word ucf3A P h c (lowW y k) _ _ _ _ ltac:((clear - H3 H5 I2 P TK Ti h; lia)) C3 _ _ _ B1 A3 ltac:((clear - A2 B2 H3 H5 I2 P Pw S1 S2 TK Ti X h; lia)) ltac:((clear - A4 H3 H5 I2 P Pw S1 S2 TK Ti X h; lia)));cbn [ucf3A uvi map unfz].
 - rewrite <-E1,V,C3. change (uD ucf3A) with 16. replace (AP P+16-(c-3)) with (Z.of_N (X+16)+q*mZ h) by (rewrite N2Z.inj_add,X_eq;change (Z.of_N 16) with 16;(clear - H5 I2 P Q TK Ti X Z0 c h;lia)).
   rewrite Z_mod_plus_full,Z.mod_small;[apply N2Z.id|]. rewrite mZ_p4,<-(lin3e481_width.radix_Z (S h)). clear - H3 H5 I2 P Pw S1 S2 TK Ti X h;lia.
 - rewrite <-E1. apply NF_lowW.
 - rewrite <-E1. apply lin3r20_jumpc.lowW_length.
Qed.
Lemma merge_own : lin3e28_merge.mwin false P h h (Z.to_N ((12*Z.of_nat P+16+4*c) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 destruct h_big as (_ & H2 & H3 & H5). destruct nat_size as (S1 & S2). destruct c_amount as [q Q]. destruct X_sixteen as (R0 & _).
 pose proof (lin3s7_blk.pow4_S h) as Pw.
 assert (Ex:exists z,12*Z.of_nat P+16+4*c= -Z.of_N (4*X+20)+z*4^Z.of_nat (S (S h))).
 { unfold P,sizeAt in *. rewrite (lin3e38_sz.AP_R _ (regPL ka _ ltac:(clear - K;lia))) in Q. pose proof (pow4_L (PL ka (S (S i)))) as U.
   destruct (window_multiple ka h i ltac:(lia) H2) as [w D]. rewrite D in U.
   assert (M4:4^Z.of_nat (S (S h))=4*mZ h) by (rewrite <-p4_eq,quad_step,mZ_p4;reflexivity).
   exists (2*w-q). rewrite M4,N2Z.inj_add,N2Z.inj_mul,X_eq. replace ((2*w-q)*(4*mZ h)) with (8*(w*mZ h)-4*(q*mZ h)) by ring. change (Z.of_N 4) with 4. change (Z.of_N 20) with 20. (clear - H3 H5 I0 Q TK Ti U X c h; lia). }
 destruct Ex as [z ->]. rewrite Z_mod_plus_full,lin3e270_merge.neg_dm by (first [clear - H3 H5 I0 P Pw R0 S1 S2 TK Ti X h; lia | clear - H5 I0 R0 TK Ti X h; lia | clear - H3 H5 I0 P Pw S1 S2 TK Ti X h; lia | lia]).
 assert (Cs:forall a d,(a=4 /\ d=20 \/ a=16 /\ d=80) -> i=2%nat /\ (a=1 /\ d=16) \/ i=2%nat /\ shape a d /\ a<>1 \/ (3<=i)%nat /\ shape a d).
 { intros a d A. destruct (le_dec 3 i) as [I3|I3];[right;right;split;[exact I3|unfold shape;tauto]|right;left;split;[clear - I0 I3;lia|split;[unfold shape;tauto|clear - A;lia]]]. }
 destruct (amount_word 4 20 (4*X+20) (S h) (Cs _ _ (or_introl (conj eq_refl eq_refl))) ltac:(rewrite N2Z.inj_add,N2Z.inj_mul,X_eq;ring) ltac:(clear - h;lia) ltac:(clear - H5 h;lia)) as (s & A1 & _).
 destruct (amount_word 16 80 (4*(4*X+20)) (S h) (Cs _ _ (or_intror (conj eq_refl eq_refl))) ltac:(rewrite !N2Z.inj_mul,N2Z.inj_add,N2Z.inj_mul,X_eq;ring) ltac:(clear - h;lia) ltac:(clear - H5 h;lia)) as (u & A2 & _).
 apply (lin3e270_merge.merge_word (4*X+20) P h ltac:((clear - H5 h; lia)) H3 ltac:((clear - H5 P Pw S1 S2 X h; lia)) ltac:((clear - H5 I0 R0 TK Ti X h; lia)) ltac:((clear - H3 H5 I0 P Pw S1 S2 TK Ti X h; lia))).
 - replace (4*X+20)%N with ((X+5)*4)%N by lia. apply N.Div0.mod_mul.
 - eapply okS_okb. rewrite ordinary_tests by apply NF_lowW. exact A1.
 - eapply okS_okb. rewrite ordinary_tests by apply NF_lowW. exact A2.
Qed.
Theorem own_okG cl h0 kc jc kk : (i=2%nat /\ cl=ucf3A \/ (3<=i)%nat /\ cl=ucb3) ->
 let e:=descriptor ka i cl h0 kc jc kk in dlo e<=v<=dM e -> okG e v.
Proof.
 intros Cl e Bd. destruct h_big as (_ & _ & H3 & H5).
 set (d:=mkLd cl P h c (lamT (S i)) (kapT ka (S i)) (Z.of_N (RloG cl P)) ((4^Z.of_nat P-(12*Z.of_nat P+16))/4) false h (12*Z.of_nat P+16) kc jc kk).
 assert (HD:LvD d).
 { destruct Cl as [(I2 & ->)|(I3 & ->)].
   - destruct (clsX_D ucf3A (or_intror (or_introl eq_refl))) as [C1 C2].
     exact (lvg_PL ucf3A ka (S (S i)) h c (lamT (S i)) (kapT ka (S i)) false h ltac:(lia) (lamT_ge _) C1 C2 (land_four I2) merge_own).
   - destruct (clsX_D ucb3 (or_introl eq_refl)) as [C1 C2].
     exact (lvg_PL ucb3 ka (S (S i)) h c (lamT (S i)) (kapT ka (S i)) false h ltac:(lia) (lamT_ge _) C1 C2 (land_high I3) merge_own). }
 exact (lin3h41_ok.ok_class d v HD eq_refl eq_refl ltac:(change (4<=P)%nat;(clear - Cl H3 P TK Ti h;lia)) Bd eq_refl).
Qed.
End Own.
Lemma hit_alg p m w rr b c d w1 w2 q1 q2 z g : 4*p=w*m -> b-rr+w1=q1*m -> c-rr+w2=q2*m -> g=w1+4*w2 ->
 p*(32+128*(d-b))-15*z-26-b-4*c=p*(32+128*(d-rr))-15*z-26-rr-4*rr+g+(32*w*(rr-b)-q1-4*q2)*m.
Proof.
 intros H1 H2 H3 ->. transitivity (p*(32+128*(d-rr))-15*z-26-rr-4*rr+(w1+4*w2)+32*(rr-b)*(w*m)-q1*m-4*(q2*m));[|ring].
 rewrite <-H1,<-H2,<-H3. ring.
Qed.
Section Hit.
Variables ka i t r : nat.
Variables B1 B2 : Z.
Local Notation B := (B1+4*B2).
Hypothesis K : (4<=ka)%nat.
Hypothesis I0 : (2<=i)%nat.
Hypothesis TK : (t<=ka)%nat.
Hypothesis F : fits i t r B.
Hypothesis Ti : (2*i+10<=t)%nat.
Let h := (ka+r-1)%nat.
Let P := sizeAt ka i.
Lemma Hbig : (2*S h<=PbK ka)%nat /\ (h<=PL ka 2)%nat /\ (2*h+h+2<=P)%nat /\ (6<=h)%nat. Proof. eapply h_big;eassumption. Qed.
Lemma Hsz : 4*(8*Z.of_nat P+11)<=p4 h. Proof. eapply h_size;eassumption. Qed.
Lemma Ham : 128*(target ka i+wave ka B)+400<=p4 (S h). Proof. eapply amount_size;eassumption. Qed.
Lemma Htp : 24<=target ka i. Proof. eapply target_pos;eassumption. Qed.
Lemma Hwp : 0<wave ka B. Proof. eapply wave_pos;eassumption. Qed.
Lemma bill_own y : Z.of_N y=5*target ka i+19+wave ka B -> allGate (childN ka i) h h 0 y=true.
Proof.
 intro E. destruct Hbig as (_ & _ & H3 & H5).
 pose proof Hsz as S1. pose proof Ham as S2.
 pose proof Htp as T0. pose proof Hwp as W0.
 pose proof (bill_lower ka i ltac:(lia)) as BL. unfold bill in BL.
 assert (Nn:childN ka i=(2*P+4)%nat) by (unfold childN;change (PL ka (S (S i))) with P;unfold P;lia).
 set (M:=(4^N.of_nat (S h))%N). assert (EM:Z.of_N M=p4 (S h)) by apply lin3e481_width.radix_Z.
 assert (U:(8*y<M)%N) by lia.
 set (a:=(M-(2*y+2))%N). assert (Ea:Z.of_N a= -10*target ka i+(-40)+(-2)*wave ka B+1*mZ h) by (rewrite mZ_p4,<-EM;unfold a;lia).
 assert (A4:(4<=a)%N) by lia.
 assert (Wd:forall Y g d q (n:=h),Z.of_N Y=g*target ka i+d+(if g=?5 then 1 else -2)*wave ka B+q*mZ h -> lin3e581_low.companion g d -> okW (lowW Y n)).
 { intros Y g d q n E0 C. destruct (safe_word Y n) as (s & R & _);[|apply okb_ok;eapply okS_okb;rewrite ordinary_tests by apply NF_lowW;exact R].
   intros j J m Hm. rewrite E0 in *. destruct (width_div j h ltac:(unfold n in J;lia)) as [b Eb]. rewrite Eb,Z.mul_assoc in Hm |- *.
   assert (Sg:signs g d (if g=?5 then 1 else -2) /\ ~(3|g)).
   { unfold lin3e581_low.companion in C. destruct C as [[-> ->]|[[-> ->]|[-> ->]]];(split;[unfold signs;cbn;(clear;lia)|intros [q0 Q0];(clear - E H5 I0 M Q0 T0 TK Ti U W0 h;lia)]). }
   destruct Sg as (Sg & N3).
   assert (Cl:clearance (g*target ka i+d+(if g=?5 then 1 else -2)*wave ka B) j).
   { apply (own_clear ka i t r B g d _ j ltac:(lia) TK F Sg N3 ltac:(unfold n,h in J;lia)). intro T.
     exact (lin3e581_wide.companion_clear ka i g d j ltac:(lia) I0 C ltac:(lia)). }
   specialize (Cl (m-q*b)). rewrite Z.mul_sub_distr_r in Cl. lia. }
 destruct (wave_div ka i t r B F 3 ltac:(destruct F as (Tr & _);lia)) as [w W]. change (p4 3) with 64 in W.
 pose proof (lin3e580_digit.target_digit ka i) as TD. pose proof (Z.div_mod (5*target ka i+19) 64 ltac:(lia)) as DD. rewrite TD in DD.
 assert (R0:((y+1) mod 64=44 \/ (y+1) mod 64=12)%N).
 { destruct (le_dec 3 i) as [I3|I3].
   - right. assert (Sx:lin3e580_digit.suffixHit i=11) by (destruct i as [|[|[|n]]];[(clear - I0;lia)|(clear - I0;lia)|(clear - I3;lia)|reflexivity]). rewrite Sx in DD.
     symmetry. apply (N.mod_unique _ _ (Z.to_N ((5*target ka i+19)/64+w)));lia.
   - left. assert (Sx:lin3e580_digit.suffixHit i=43) by (replace i with 2%nat by lia;reflexivity). rewrite Sx in DD.
     symmetry. apply (N.mod_unique _ _ (Z.to_N ((5*target ka i+19)/64+w)));lia. }
 assert (Am:(a mod 4=0)%N).
 { pose proof (N.div_mod (y+1) 64 ltac:(lia)) as V. assert (Mq:(M=4*4^N.of_nat h)%N) by (unfold M;rewrite Nat2N.inj_succ,N.pow_succ_r';reflexivity).
   symmetry. destruct R0 as [R0|R0];rewrite R0 in V;[apply (N.mod_unique _ _ (4^N.of_nat h-32*((y+1)/64)-22))|apply (N.mod_unique _ _ (4^N.of_nat h-32*((y+1)/64)-6))];unfold a;(first [clear - A4 BL E H3 H5 I0 M Mq Nn P R0 TK Ti U V W W0 a h; (first [clear - E M Mq V h; lia | clear - E M h; lia | lia]) | clear; lia | lia]). }
 assert (S1':(8*N.of_nat (childN ka i)+7<=4^N.of_nat h)%N) by (apply N2Z.inj_le;rewrite lin3e481_width.radix_Z,Nn;(clear - A4 H3 H5 I0 M P R0 S1 TK Ti a h;lia)).
 apply (lin3e581_prices.both_prices (childN ka i) h h y ltac:((clear - H5 h; lia)) ltac:((clear - H5 h; lia)) ltac:(rewrite Nn;(clear - A4 H3 H5 I0 M P R0 TK Ti a h; lia)) ltac:(rewrite Nn;(clear - A4 H3 H5 I0 M P R0 TK Ti a h; lia)) S1' ltac:((clear - A4 BL E H5 M Nn P R0 W W0 a h; lia)) U R0).
 - exact Am.
 - apply (Wd _ 5 24 0);[rewrite N2Z.inj_add,E;change (Z.of_N 5) with 5;change (5=?5) with true;cbv iota;ring|left;split;reflexivity].
 - apply (Wd _ (-10) (-40) 1);[exact Ea|right;left;split;reflexivity].
 - apply (Wd _ (-10) (-44) 1);[change (-10=?5) with false;cbv iota;rewrite N2Z.inj_sub by exact A4;change (Z.of_N 4) with 4;fold M;fold a;(clear - A4 Ea H5 M R0 a h;lia)|right;right;split;reflexivity].
Qed.
Theorem own_hit Mb Mc b c d : waved ka i h Mb B1 -> waved ka i h Mc B2 ->
 vL (lamT (S i)) (kapT ka (S i)) b=Mb -> vL (lamT (S i)) (kapT ka (S i)) c=Mc ->
 0<=hitY P b c d -> accepts P (hitY P b c d).
Proof.
 intros Wb Wc Eb Ec Y0. destruct Hbig as (H1 & H2 & H3 & H5).
 destruct (class_of ka i h B1 Mb b ltac:(lia) H1 Wb Eb) as [q1 Q1]. destruct (class_of ka i h B2 Mc c ltac:(lia) H1 Wc Ec) as [q2 Q2].
 set (y:=Z.to_N (5*target ka i+19+wave ka B)). pose proof Htp as T0. pose proof Hwp as W0.
 assert (E:Z.of_N y=5*target ka i+19+wave ka B) by (unfold y;rewrite Z2N.id;lia).
 pose proof Ham as S2.
 exists h,h,0%nat.
 assert (R:(Z.to_N (hitY P b c d) mod 4^N.of_nat (S h)=y)%N).
 { apply (lin3e531_accept.mod_price _ y h Y0);[|apply N2Z.inj_lt;rewrite lin3e481_width.radix_Z,E;lia].
   assert (HB:hitY P (residue ka h i) (residue ka h i) d mod mZ h=(5*target ka i+19) mod mZ h).
   { assert (Rr:residue ka h i mod mZ h=residue ka h i) by (unfold residue;apply Z.mod_mod;pose proof (mZ_pos h);lia).
     exact (lin3e272_residue.hit_mod_target P (mZ h) (residue ka h i) (residue ka h i) d (residue ka h i) (target ka i) (regPL ka _ ltac:(lia)) (mZ_pos h)
      (window_multiple ka h i ltac:(lia) H2) (small_residue ka h i ltac:(lia) H1 H2) Rr Rr). }
   destruct (window_multiple ka h i ltac:(lia) H2) as [w Wm]. change (PL ka (S (S i))) with P in Wm.
   assert (P1:4^Z.of_nat (S P)=4*4^Z.of_nat P) by (rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity). rewrite P1 in Wm.
   assert (D:hitY P b c d=hitY P (residue ka h i) (residue ka h i) d+wave ka B+(32*w*(residue ka h i-b)-q1-4*q2)*mZ h).
   { unfold hitY,wave in *. clear - Wm Q1 Q2. revert Wm Q1 Q2. generalize (4^Z.of_nat P). generalize (mZ h),(residue ka h i),(87+30*p4 ka),(Z.of_nat P). intros m rr g z p Wm Q1 Q2.
     apply (hit_alg p m w rr b c d (g*B1) (g*B2) q1 q2 z _ Wm Q1 Q2). ring. }
   rewrite D,Z_mod_plus_full,E. rewrite Z.add_mod,HB,<-Z.add_mod by (pose proof (mZ_pos h);(clear - H P h;lia)). reflexivity. }
 rewrite R. exact (bill_own y E).
Qed.
End Hit.
End lin3ex6_row.
