(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require Helper TM.
From L3 Require Import c4_to_r14_win c7_to_e531_head d0_to_e18_cycle e0_to_e0_fastphi e112_to_e216_room e206_to_e618_low e210_to_e690_price e221_to_e308_gate
 e28_to_e28_merge e28_to_xs8_can e33_to_e509_amount e35_to_e702_origin e360_to_e496_extra e37_to_e127_toti e38_to_e38_fin e481_to_xu7_next e488_to_e607_rise
 e494_to_h10_route e495_to_e498_short e89_to_e701_range e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e497_join.
Import Individual62 lin3r_rules lin3e35_kap lin3e92_inv lin3e9_unit lin3e222_child lin3e224_class lin3e223_eight lin3e224_rear lin3e497_norm lin3e497_balance
 lin3e495_class lin3e495_res lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem relay_balance ka i t s x u v :
 (4<=ka)%nat -> (2*(2+t)+5<=i /\ i+14<=12*ka)%nat ->
 carryData ka i t s x -> carryData ka (i+8) (S (S t)) u v ->
 let a:=newGap ka (i+8) (S (S t)) s x in
 let B:=Z.of_nat (afterChild ka a)-Z.of_N (bOf (above ka) u) in
 B=balanced ka (remT ka i (2+t)) /\
 forall w, (2*w<=P0K ka)%nat -> B mod p4 w=upper_res ka i t w.
Proof.
 intros K H A C a B.
 assert (E:B=balanced ka (remT ka i (2+t))).
 { unfold B,a. rewrite (direct_balance ka i t (i+8) (S (S t)) s x u v K ltac:(lia) ltac:(lia) A C).
   unfold balanced. rewrite (shift_direct ka i t ltac:(lia) ltac:(unfold expOK;lia)). reflexivity. }
 split;[exact E|]. intros w W. rewrite E. apply upper_residue;try lia. unfold shift_exp. lia.
Qed.
Local Open Scope nat_scope.
End lin3e497_join.

Module lin3e498_num.
Import lin3b1_jump lin3e35_kap lin3e20_zone lin3e9_unit lin3e9_inv lin3e35_hcr lin3e38_sz lin3e223_place Znumtheory Zpow_facts lin3e38_fin
 lin3e28_merge lin3e495_res lin3e498_short lin3e498_cross lin3e28_crit lin3e12_inv2 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma high_exact ka : (4<=ka)%nat -> high_size ka=Z.of_nat (upperP ka).
Proof.
 intro K. pose proof (lK_Z ka ltac:(lia)).
 unfold high_size,upperP,Pnx,PK,P0K. rewrite p4_eq. lia.
Qed.
Lemma nat_test a b : (N.of_nat a<=?N.of_nat b)%N=Nat.leb a b.
Proof.
 destruct (Nat.leb a b) eqn:E.
 - apply Nat.leb_le in E. apply N.leb_le. lia.
 - apply Nat.leb_gt in E. apply N.leb_gt. lia.
Qed.
Lemma merge_numeric P k h d :
 merge_number (N.of_nat P) k h d=mwin false P k h d.
Proof.
 unfold merge_number,mwin,crB4. cbv zeta. rewrite !lin3c7_cross.lowWL_eq.
 rewrite nat_test. replace (N.of_nat (2*P+1)) with (2*N.of_nat P+1)%N by lia.
 replace (N.of_nat (S P)) with (N.of_nat P+1)%N by lia. reflexivity.
Qed.
Lemma high_mod P h c : RegSz P -> (S h<=P)%nat ->
 (AP P+4-(c-c mod 4)) mod mZ h=
 (-12-3*Z.of_N (N.of_nat P)+4-(c-c mod 4)) mod mZ h.
Proof.
 intros R H. rewrite (AP_R _ R). pose proof (L_A _ R).
 set (x:=-12-3*Z.of_N (N.of_nat P)+4-(c-c mod 4)).
 replace (6*Z.of_N (LpN P)-3*Z.of_nat P-10+4-(c-c mod 4))
   with (x+8*4^Z.of_nat P) by (unfold x;lia).
 replace (Z.of_nat P) with (Z.of_nat (P-S h)+Z.of_nat (S h)) by lia.
 rewrite Z.pow_add_r by lia. rewrite Z.mul_assoc. unfold mZ. apply Z.mod_add. apply Z.pow_nonzero;lia.
Qed.
Lemma land_numeric P h c : RegSz P -> (S h<=P)%nat ->
 land_number (N.of_nat P) h c=Wok2 P h c.
Proof.
 intros R H. unfold land_number,Wok2. cbv zeta. rewrite !lin3c7_cross.lowWL_eq.
 rewrite nat_test,(high_mod _ _ _ R H),Nat2N.inj_sub. reflexivity.
Qed.
Theorem high_numeric ka i t h :
 (4<=ka)%nat -> (S h<=upperP ka)%nat ->
 (high_test ka i t h=(true,true) <->
 highWindow ka h (ka+5) (upper_res ka i t (S h))).
Proof.
 intros K H. unfold high_test,highWindow,D02K. fold (upperP ka).
 rewrite high_exact by exact K.
 replace (Z.to_N (Z.of_nat (upperP ka))) with (N.of_nat (upperP ka)) by lia.
 rewrite land_numeric by (try exact H;apply regP2;lia).
 rewrite merge_numeric,p4_eq. split;[intro E;inversion E;auto|intros [A B];rewrite A,B;reflexivity].
Qed.
End lin3e498_num.

Module lin3xu7_high.
(* the landing and merging test high_test ka i t (ka+9), for every level ka >= L+2; C is the constant of the index (i,t), G = 115+87*C.
   With s = (5960*4^ka + G)/15 the residue is 4^(ka+10) - s; the landing word is s - 184*4^ka + 35, the merging word 4*s - 736*4^ka + 144. *)
Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3r14_win lin3r20_jumpc lin3e9_inv lin3e12_unit2 lin3e12_inv2 lin3e19_can lin3e495_res lin3e498_short
 lin3xu7_ok lin3xu7_next.
Local Open Scope N_scope.
Lemma tail3_app u : tail3 (u++[pB;pD;pD])=Some u.
Proof. unfold tail3. rewrite rev_app_distr. cbn [rev app]. rewrite rev_involutive. reflexivity. Qed.
Lemma slack_of w n : okW w -> Tv w+sD w+3*n+4<=p4 (S (length w)) -> exists l s,okS w=Some (l,s) /\ (n<=?s)=true.
Proof.
 intros O B. destruct (lin3e503_back.ok_complete w O) as (l & s & E). exists l,s. split;[exact E|].
 destruct (okS_ok _ _ _ E) as (_ & L & V). apply N.leb_le.
 pose proof (T_rel w) as R. pose proof (LpN_q (length w)) as Q. lia.
Qed.
Definition highG (C:Z) : Z := (115+87*C)%Z.
Definition highT (C:Z) (L:nat) : bool :=
 (0<=?C)%Z && (C mod 2^30=?0)%Z && (highG C mod 15=?10)%Z && Nat.leb 6 L &&
 famT (-(highG C+525)) L && famT (-(4*highG C+660)) L && famT (-(4*highG C+2160)) L && famT (-(16*highG C+8640)) L.
Section High.
Variables (ka i t L:nat).
Let C := (273537564925*coreY i (2+t))%Z.
Hypothesis T : highT C L=true.
Hypothesis Ka : (L+2<=ka)%nat.
Let U := p4 ka.
Lemma u_facts : exists v x c,U=3*v+1 /\ U=256*x /\ 100*N.of_nat ka+100<=U /\ (16*highG C+8640<Z.of_N U)%Z /\ (C=2^30*c /\ 0<=C /\ highG C mod 15=10)%Z.
Proof.
 unfold highT in T. rewrite !andb_true_iff in T. destruct T as (((((((P & D) & R) & T0) & _) & _) & _) & F). apply Nat.leb_le in T0. apply Z.leb_le in P. apply Z.eqb_eq in D,R.
 destruct (u_three ka) as (v & V). destruct (u_big ka ltac:(lia)) as (x & X). exists v,x,(C/2^30)%Z. split;[exact V|]. split;[exact X|]. split;[apply lin_u;lia|]. split.
 - unfold famT in F. rewrite !andb_true_iff in F. destruct F as ((((_ & Ab) & _) & _) & _). apply Z.ltb_lt in Ab.
   pose proof (N.pow_le_mono_r 4 (N.of_nat L) (N.of_nat ka) ltac:(lia) ltac:(lia)). unfold U. unfold highG in *. clearbody C. lia.
 - split;[|exact (conj P R)]. pose proof (Z.div_mod C (2^30) ltac:(clear;lia)) as E. rewrite D,Z.add_0_r in E. exact E.
Qed.
Lemma s_ex : exists s,(15*Z.of_N s=5960*Z.of_N U+highG C)%Z.
Proof.
 destruct u_facts as (v & x & c & V & _ & _ & _ & _ & P & R). exists (Z.to_N (1192*Z.of_N v+(5960+highG C)/15)).
 assert (P0:(0<=highG C)%Z) by (unfold highG;lia). set (G:=highG C) in *. clearbody G.
 pose proof (Z.div_mod G 15 ltac:(clear;lia)) as D. rewrite R in D. replace (5960+G)%Z with ((398+G/15)*15)%Z by lia. rewrite Z.div_mul,Z2N.id by lia. lia.
Qed.
Lemma res_is s w : (15*Z.of_N s=5960*Z.of_N U+highG C)%Z -> (w<=ka+15)%nat -> upper_res ka i t w=((-Z.of_N s) mod Z.of_N (p4 w))%Z.
Proof.
 intros E W. destruct u_facts as (_ & _ & c & _ & _ & _ & _ & Hc & _). unfold upper_res. rewrite core_yq,!p4ZN. fold U.
 assert (exists q,(2^30*Z.of_N U=Z.of_N (p4 w)*q)%Z) as (q & Q).
 { exists (Z.of_N (p4 (ka+15-w))). change (2^30)%Z with (Z.of_N (p4 15)). unfold U. rewrite <-!N2Z.inj_mul,<-!p4_add. do 3 f_equal. lia. }
 replace (273537564925*(coreY i (2+t)*(87+30*Z.of_N U)))%Z with (C*(87+30*Z.of_N U))%Z by (unfold C;ring).
 rewrite <-p4ZN. rewrite (lin3e482_digits.residue15 w (-Z.of_N s)%Z (-(5960*Z.of_N U+115+C*(87+30*Z.of_N U)))%Z (30*c*q)%Z).
 - f_equal. ring.
 - rewrite p4ZN. unfold highG in E.
   replace (Z.of_N (p4 w)*(30*c*q))%Z with (30*c*(Z.of_N (p4 w)*q))%Z by ring. rewrite <-Q.
   replace (30*c*(2^30*Z.of_N U))%Z with (30*C*Z.of_N U)%Z by (rewrite Hc;ring). lia.
Qed.
Lemma g_byte : exists g,(highG C=256*g+115)%Z.
Proof. destruct u_facts as (_ & _ & c & _ & _ & _ & _ & Hc & _). exists (87*2^22*c)%Z. unfold highG. rewrite Hc. ring. Qed.
Theorem high_all : high_test ka i t (ka+9)=(true,true).
Proof.
 destruct s_ex as (s & Hs). destruct u_facts as (v & x & c0 & V & X & Lu & Gu & _ & Cp & _). destruct g_byte as (g & Gm).
 pose proof T as T'. unfold highT in T'. rewrite !andb_true_iff in T'. destruct T' as (((((_ & T0) & F1) & F2) & F3) & F4). apply Nat.leb_le in T0.
 assert (Gp:(0<=highG C)%Z) by (unfold highG;lia).
 assert (S256:exists h,s=256*h+93).
 { exists (s/256). pose proof (N.div_mod s 256 ltac:(lia)) as D. pose proof (N.mod_lt s 256 ltac:(clear;lia)). clearbody C. lia. }
 destruct S256 as (h & Sh). assert (Su:s<=399*U) by (clear - Hs Gu Gp Lu;lia). assert (Sl:397*U<=s) by (clear - Hs Gu Gp Lu;lia).
 assert (M1:p4 (S (ka+9))=1048576*U). { replace (S (ka+9)) with (10+ka)%nat by lia. rewrite p4_add. reflexivity. }
 assert (M2:p4 (S (S (ka+9)))=4194304*U) by (rewrite pow4_S,M1;lia).
 pose proof (res_is s (S (ka+9)) Hs ltac:(lia)) as Rc. set (G:=highG C) in *. clearbody G. clear Gm Cp.
 assert (Pz:high_size ka=Z.of_N (184*v+48)).
 { unfold high_size. rewrite p4ZN. fold U. rewrite V. replace (Z.of_N (3*v+1)-1)%Z with (Z.of_N v*3)%Z by lia. rewrite Z.div_mul by lia. lia. }
 assert (Cr:upper_res ka i t (S (ka+9))=Z.of_N (1048576*U-s)).
 { rewrite Rc,M1. symmetry. apply (Z.mod_unique _ _ (-1)%Z);[left;(clear - Gp Gu Hs Sh Su U X; lia)|(clear - Gp Gu Hs Sh Su U X; lia)]. }
 unfold high_test. rewrite Pz,Cr,N2Z.id. f_equal.
 - set (y:=s+35-184*U). assert (Yb:y+184*U=s+35) by (clear - Sl;lia). clearbody y. assert (Hy:(15*Z.of_N y=3200*Z.of_N U+G+525)%Z) by (clear - Yb Hs Gp Gu;lia).
   assert (Y128:y mod 256=128). { replace y with (128+(h-184*x)*256) by (clear - Cr Gp Hs M1 Rc Sh Su U V X Yb;lia). rewrite N.Div0.mod_add. reflexivity. }
   assert (C4:(Z.of_N (1048576*U-s) mod 4=3)%Z).
   { symmetry. apply (Z.mod_unique _ _ (Z.of_N (262144*U-64*h-24))%Z);[left;(clear; lia)|(clear - Cr Sh Su U; lia)]. }
   assert (Ey:Z.to_N ((-12-3*Z.of_N (184*v+48)+4-(Z.of_N (1048576*U-s)-Z.of_N (1048576*U-s) mod 4)) mod mZ (ka+9))=y).
   { rewrite C4. unfold mZ. replace (4^Z.of_nat (S (ka+9)))%Z with (Z.of_N (1048576*U)) by (rewrite <-M1,N2Z.inj_pow,nat_N_Z;reflexivity).
     rewrite <-(N2Z.id y). f_equal. symmetry. apply (Z.mod_unique _ _ (-1)%Z);[left;(clear - Cr Hs Hy M1 Rc U Y128; lia)|(clear - Cr M1 Rc U V Y128 Yb; lia)]. }
   unfold land_number. cbv zeta. rewrite !lin3c7_cross.lowWL_eq, Ey,C4. change (3=?3)%Z with true.
   assert (Y4:y mod 4=0). { pose proof (N.div_mod y 256 ltac:(clear;lia)) as D. rewrite Y128 in D. rewrite D. replace (256*(y/256)+128) with ((64*(y/256)+32)*4) by (clear;lia). apply N.Div0.mod_mul. }
   rewrite Y4. change (0=?0) with true.
   assert (Lw:exists u,lowW y (ka+9)=u++[pB;pD;pD] /\ NF u /\ length u=(ka+6)%nat).
   { destruct (lowW_hi (ka+6) 3 y) as (u & Eu). replace (ka+6+3)%nat with (ka+9)%nat in Eu by (clear;lia).
     assert (E3:lowW y 3=[pB;pD;pD]) by (rewrite lin3r20_jumpc.lowW_mod;change (4^N.of_nat 4) with 256;rewrite Y128;reflexivity). rewrite E3 in Eu.
     exists u. split;[exact Eu|]. pose proof (NF_lowW y (ka+9)) as Nl. rewrite Eu in Nl. split;[exact (proj1 (proj1 (NF_app _ _) Nl))|].
     pose proof (lowW_length y (ka+9)) as Ln. rewrite Eu,length_app in Ln. cbn [length] in Ln. clear - Ln. lia. }
   destruct Lw as (u & Eu & Nu & Lu').
   assert (Ty:Tv (u++[pB;pD;pD])=y) by (rewrite <-Eu;apply Tv_small;[rewrite M1;clear - Yb Su Lu;lia|exact Y4]).
   assert (Bu:sD u<=4*N.of_nat (ka+6)) by (rewrite <-Lu';apply (sD_NF_bnd u Nu)).
   rewrite Eu,tail3_app.
   assert (O1:okW (wIn u)).
   { unfold wIn. replace (u++[pB;pD;pDp]) with ((u++[pB;pD])++[pDp]) by (rewrite <-app_assoc;reflexivity). apply okW_last.
     - apply NF_app. split;[exact Nu|repeat constructor].
     - rewrite <-app_assoc. cbn [app]. rewrite <-Eu. apply (fam_ok (-(G+525)) L ka);[exact F1|exact Ka|exists 3200%Z;rewrite p4ZN;fold U;clear - Hy;lia|clear;lia]. }
   assert (To:Tv (u++[pC;pB;pB;pD])=4*y-96).
   { rewrite Tv_app in *. cbn [length Tv tdg] in *. change (4^N.of_nat 4) with 256. change (4^N.of_nat 3) with 64 in *. change (4^N.of_nat 2) with 16 in *. change (4^N.of_nat 1) with 4 in *. clear - Ty. lia. }
   assert (O2:okW (wOut u)).
   { unfold wOut. replace (u++[pC;pB;pB;pDp]) with ((u++[pC;pB;pB])++[pDp]) by (rewrite <-app_assoc;reflexivity). apply okW_last.
     - apply NF_app. split;[exact Nu|repeat constructor].
     - rewrite <-app_assoc. cbn [app]. rewrite <-(lowW_self (u++[pC;pB;pB;pD])) by (apply NF_app;split;[exact Nu|repeat constructor]).
       rewrite To,length_app,Lu'. cbn [length]. apply (fam_ok (-(4*G+660)) L ka);[exact F2|exact Ka|exists 12800%Z;rewrite p4ZN;fold U;clear - Hy Yb Sl;lia|clear;lia]. }
   destruct (slack_of (wIn u) (184*v+48-N.of_nat (ka+9)) O1) as (l1 & s1 & E1 & B1).
   { rewrite Tv_wIn. unfold wNF. rewrite Ty. unfold wIn. rewrite sD_app,length_app,Lu'. cbn [sD dlt length]. replace (S (ka+6+3)) with (S (ka+9)) by (clear;lia). rewrite M1. pose proof (N.le_sub_l (184*v+48) (N.of_nat (ka+9))) as Q. set (n:=184*v+48-N.of_nat (ka+9)) in *. clearbody n. clear - Yb Su Bu V Lu Q. lia. }
   destruct (slack_of (wOut u) (184*v+48-N.of_nat (ka+9)) O2) as (l2 & s2 & E2 & B2).
   { assert (Td:Tv (wOut u)=4*y-96) by (rewrite <-To;unfold wOut;rewrite !Tv_app;reflexivity). rewrite Td. unfold wOut. rewrite sD_app,length_app,Lu'. cbn [sD dlt length]. replace (S (ka+6+4)) with (S (S (ka+9))) by (clear;lia). rewrite M2. pose proof (N.le_sub_l (184*v+48) (N.of_nat (ka+9))) as Q. set (n:=184*v+48-N.of_nat (ka+9)) in *. clearbody n. clear - Yb Su Bu V Lu Q. lia. }
   rewrite E1,E2,B1,B2.
   repeat (apply andb_true_iff;split);try reflexivity;[apply Nat.leb_le;clear;lia|apply N.leb_le;clear - V Lu;lia].
 - set (y:=4*s+144-736*U). assert (Yb:y+736*U=4*s+144) by (unfold y;clear - Sl;lia). assert (Hy:(15*Z.of_N y=12800*Z.of_N U+4*G+2160)%Z) by (clear - Yb Hs;lia). assert (Yu:100*U<=y<=1000*U) by (clear - Yb Su Sl Lu;lia). assert (Yq:y=(s+36-184*U)*4) by (clear - Yb Sl;lia). clearbody y.
   assert (Ed:Z.to_N ((12*Z.of_N (184*v+48)+16+4*Z.of_N (1048576*U-s)) mod lin3e93_sweep.p4 (S (S (ka+9))))=4194304*U-y).
   { rewrite p4ZN,M2. rewrite <-(N2Z.id (4194304*U-y)). f_equal. symmetry. apply (Z.mod_unique _ _ 0%Z);[left;clear - Yu Lu;lia|clear - Yb V Su Sl Yu;lia]. }
   rewrite Ed. unfold merge_number. rewrite !M2. cbv zeta. rewrite !lin3c7_cross.lowWL_eq.
   replace (4194304*U-(4194304*U-y)) with y by (clear - Yu;lia). rewrite (N.mod_small y) by (clear - Yu Lu;lia).
   assert (Y4:y mod 4=0). { rewrite Yq. apply N.Div0.mod_mul. }
   assert (O1:okW (lowW y (S (ka+9)))) by (apply (fam_ok (-(4*G+2160)) L ka);[exact F3|exact Ka|exists 12800%Z;rewrite p4ZN;fold U;clear - Hy;lia|clear;lia]).
   assert (O2:okW (lowW (4*y) (ka+9+1))) by (apply (fam_ok (-(16*G+8640)) L ka);[exact F4|exact Ka|exists 51200%Z;rewrite p4ZN;fold U;clear - Hy;lia|clear;lia]).
   rewrite (win_ok y (S (ka+9)) (4*(184*v+48+1)) _ M2 Y4 O1) by (clear - Yu V Lu;lia). rewrite (lin3e35_mwin.okW_okb _ O2).
   assert (P9:p4 (ka+9)=262144*U) by (rewrite Nat.add_comm,p4_add;reflexivity). assert (P5:p4 (ka+5)=1024*U) by (rewrite Nat.add_comm,p4_add;reflexivity).
   rewrite P9,P5. rewrite (N.div_small y) by (clear - Yu Lu;lia). change (0 mod 4=?3) with false.
   assert (D4:(4194304*U-y) mod 4=0). { replace (4194304*U-y) with ((1048576*U+184*U-s-36)*4) by (clear - Yb Yu Su Lu;lia). apply N.Div0.mod_mul. }
   rewrite D4. destruct (N.eqb_spec (4194304*U-y) 0) as [Z0|_];[exfalso;clear - Z0 Yu Lu;lia|].
   repeat (apply andb_true_iff;split);try reflexivity;try (apply Nat.leb_le;clear;lia);apply N.leb_le;clear - V Lu;lia.
Qed.
End High.
End lin3xu7_high.

Module lin3e498_window.
(* Both openings need a height between ka+5 and ka+9. *)
Import lin3e223_place Znumtheory Zpow_facts lin3e495_res lin3e498_cross lin3e498_num lin3e38_win lin3e498_short lin3e35_kap lin3e482_digits.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem choose_high ka a : a<=1 -> 4+a<=ka ->
 let i:=12-3*a in let t:=1-a in
 exists h, 2*S h<=P0K ka /\ highWindow ka h (ka+5) (upper_res ka i t (S h)).
Proof.
 intros A K i t.
 assert (Test:exists d, d<=9 /\ high_test ka i t (ka+d)=(true,true)).
 { destruct (le_lt_dec 54 ka) as [L|L].
   - exists 9. split;[lia|]. unfold i,t. destruct a as [|[|a]];[| |lia].
     + exact (lin3xu7_high.high_all ka 12 1 52 ltac:(vm_compute;reflexivity) L).
     + exact (lin3xu7_high.high_all ka 9 0 45 ltac:(vm_compute;reflexivity) ltac:(lia)).
   - assert (Tests:forallb (fun k=>existsb (fun d=>let '(x,y):=high_test k i t (k+d) in andb x y)
        (seq 5 5)) (seq (4+a) (50-a))=true).
     { unfold i,t. destruct a as [|[|a]];[| |lia];vm_compute;reflexivity. }
     rewrite forallb_forall in Tests. specialize (Tests ka ltac:(apply in_seq;lia)).
     apply existsb_exists in Tests. destruct Tests as (d & Range & H). apply in_seq in Range.
     exists d. split;[lia|]. cbv beta in H. destruct (high_test _ _ _ _) as [[] []];cbn in H;congruence. }
 destruct Test as (d & D & H). exists (ka+d). split;[apply fits_digits;lia|].
 exact (proj1 (high_numeric ka i t (ka+d) ltac:(lia)
   ltac:(unfold upperP;pose proof (P2_ka ka ltac:(lia));lia)) H).
Qed.
End lin3e498_window.

Module lin3i26_chain.
Import Individual62 lin3r_rules lin3e92_inv lin3e213_pair lin3e223_place lin3e223_return lin3e223_eight lin3e224_cross lin3e93_sweep lin3e216_room
 lin3e222_pair lin3e223_cycle lin3e223_lower lin3e224_rear lin3e224_merge lin3e224_class lin3e225_gap lin3e486_front lin3e493_land lin3e494_front
 lin3e494_place lin3e494_cycle lin3e495_res lin3e496_relay lin3e497_join lin3e498_band lin3e498_merge lin3e492_up lin3e498_window lin3e492_prove.
Local Open Scope nat_scope.
Definition relayStack ka i l :=
 two_in ka i (two_in ka (i+2) (two_in ka (i+4) (four_pairs ka i l))).
(* A paid stripe enters at index 12 with one pair on the regular line
   or at index 9 with no pair on the irregular line. *)
Theorem open_chain ka a W l R z :
 let i:=12-3*a in let t:=1-a in
 a<=1 -> 4+a<=ka -> upperP ka+5<=z -> (2*p4 z<=Z.of_nat W<=120*p4 z)%Z ->
 exists s x u v rho b,
 let g:=cycleRear ka i t W in let y:=upperRemainder ka s g in
 let dd:=balanced ka (remT ka i (2+t)) in
 carryData ka i t s x /\ carryData ka (i+8) (S (S t)) u v /\
 (p4 z<=3*Z.of_nat y /\ Z.of_nat y<=120*p4 z)%Z /\
 highBand ka dd /\ highPaid ka dd rho b /\
 placed ka i (S t) (relayStack ka i l) W R -[tm]->+
 highState ka l (stripe ka (i+8+6) (S (S (S (S t))))) (bigToken u v) y R rho b.
Proof.
 intros i t A0 K0 Z2 (Wlo & Whi).
 assert (K:4<=ka) by lia.
 assert (I:2*(2+t)+5<=i) by (unfold i,t;lia).
 assert (J:i+20<=12*ka) by (unfold i;lia).
 assert (N:2+t+4<=9) by (unfold t;lia).
 destruct (first_tests ka a 0 A0 K0 ltac:(lia)) as (d1 & D1 & T1).
 destruct (first_tests ka a 1 A0 K0 ltac:(lia)) as (d2 & D2 & T2).
 destruct (choose_high ka a A0 K0) as (h & Hh & HW).
 replace (12-3*a+8*0) with i in T1 by (unfold i;lia).
 replace (3-a+2*0) with (2+t) in T1 by (unfold t;lia).
 replace (3-a+2*1) with (2+S (S t)) in T2 by (unfold t;lia).
 assert (H3:3<=ka) by lia. clear A0.
 assert (Z1:S (S (sizeM ka))<=z).
 { unfold upperP,lin3e20_zone.Pnx in Z2.
   unfold sizeM,lin3e20_zone.PEof. clear - Z2. lia. }
 destruct (early_cycle ka i t W (four_pairs ka i l) R z K ltac:(lia) ltac:(lia) ltac:(lia) Z1 Wlo)
   as ((B & E) & (T & A) & rho & m1 & M1 & Go).
 set (g:=cycleRear ka i t W) in *.
 assert (OK:lin3e92_inv.expOK i (2+t)) by (unfold lin3e92_inv.expOK;clear - I;lia).
 destruct (tested_ascent ka i (2+t) d1 (produced ka i t) rho m1 g (four_pairs ka i l)
   (stripe ka (i+6) (S (S t))) R K ltac:(lia) OK ltac:(lia) D1 T1 B M1 E T)
   as (_ & s & x & C & Up1).
 destruct (through_relay ka i t s x g l R z K I ltac:(lia) N C Z2 A)
   as ((Y & _) & (G1 & G2) & (P1 & _) & rho2 & b2 & Pay & Path).
 set (f:=newGap ka (i+8) (S (S t)) s x) in *.
 set (y:=upperRemainder ka s g) in *.
 set (xs:=stripe ka (i+8+6) (S (S (S (S t))))) in *.
 destruct (tested_ascent ka (i+8) (2+S (S t)) d2 (produced ka (i+8) (S (S t))) rho2 b2 f l xs (nextRear ka y R)
   K ltac:(lia) ltac:(unfold lin3e92_inv.expOK;clear - I;lia) ltac:(lia) D2 T2 G1 Pay G2 P1)
   as (_ & u & v & V & Up2).
 destruct (relay_balance ka i t s x u v K ltac:(lia) C V) as (Eb & Tb).
 fold f in Eb,Tb.
 assert (L:4100<=y).
 { pose proof (compare_p4 8 z ltac:(unfold upperP,lin3e20_zone.Pnx in Z2;clear - Z2;lia)) as Q.
   change (65536<=p4 z)%Z in Q. clear - Y Q. lia. }
 pose proof (early_band ka i t K OK J) as Bd.
 pose proof (Tb (S h) Hh) as Res. rewrite p4_eq in Res.
 destruct (moving_merge ka l xs u v f y R h (ka+5) (upper_res ka i t (S h))
   H3 (proj1 V) L (eq_ind_r (highBand ka) Bd Eb) Res HW)
   as (rho3 & b3 & Paid & Step).
 rewrite Eb in Paid.
 exists s,x,u,v,rho3,b3. cbv zeta. fold g y.
 split;[exact C|]. split;[exact V|]. split.
 { split;[exact Y|].
   pose proof (shrink_upper ka s g H3 (proj1 C)) as S1. fold y in S1.
   destruct (early_data ka (i+2) (S (2+t)) K ltac:(lia) ltac:(lia)) as (_ & [A0 _] & _).
   pose proof (shrink_merge ka (i+2) (S (2+t)) W H3 ltac:(clear - A0;lia)) as S2.
   change (g<=W) in S2. clear - S1 S2 Whi. lia. }
 split;[exact Bd|]. split;[exact Paid|].
 eapply progress_trans;[exact Go|]. eapply progress_trans;[exact Up1|].
 eapply progress_trans;[exact Path|]. eapply progress_trans;[exact Up2|exact Step].
Qed.
End lin3i26_chain.
