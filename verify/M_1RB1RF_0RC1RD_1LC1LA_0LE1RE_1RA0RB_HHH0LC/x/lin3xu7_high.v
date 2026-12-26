(* lin3xu7_high: the landing and merging test of the line's opening, high_test ka 9 0 (ka+9), for every level ka >= L+2 (stage lin3xu7).
   With s = (5960*4^ka + G)/15 the residue is 4^(ka+10) - s; the landing word is s - 184*4^ka + 35, the merging word 4*s - 736*4^ka + 144. *)
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3b1_jump lin3e0_fastphi lin3s7_blk lin3r14_win lin3r20_jumpc lin3e9_inv lin3e12_unit2 lin3e12_inv2 lin3e19_can lin3e28_cert lin3e495_res lin3e498_short lin3xu7_ok lin3xu7_next.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Lemma tail3_app u : tail3 (u++[pB;pD;pD])=Some u.
Proof. unfold tail3. rewrite rev_app_distr. cbn [rev app]. rewrite rev_involutive. reflexivity. Qed.
Lemma slack_of w n : okW w -> Tv w+sD w+3*n+4<=p4 (S (length w)) -> exists l s,okS w=Some (l,s) /\ (n<=?s)=true.
Proof.
 intros O B. destruct (okS_of w O) as (s & S1 & S2). exists (LpN (length w)),s. split;[exact S1|]. apply N.leb_le.
 pose proof (T_rel w) as R. pose proof (LpN_q (length w)) as Q. lia.
Qed.
Definition highC : Z := (273537564925*1479*2^30)%Z.
Definition highG : Z := (115+87*highC)%Z.
Definition highT (L:nat) : bool :=
 Nat.leb 6 L && famT (-(highG+525)) L && famT (-(4*highG+660)) L && famT (-(4*highG+2160)) L && famT (-(16*highG+8640)) L.
Section High.
Variables (ka L:nat).
Hypothesis T : highT L=true.
Hypothesis Ka : (L+2<=ka)%nat.
Let U := p4 ka.
Lemma Yq9 : lin3e83_law.Yq ka 9 (2+0)=(1479*2^30*(87+30*Z.of_N U))%Z.
Proof.
 unfold lin3e83_law.Yq,lin3e83_law.cqK,lin3e83_law.uK. rewrite lin3e83_law.p2_pow. rewrite <-lin3e93_sweep.p4_eq,p4ZN. fold U.
 change (Z.of_nat (2+0-2)) with 0%Z. change (4*Z.of_nat 9-6-8*0)%Z with 30%Z. ring.
Qed.
Lemma u_facts : exists v x,U=3*v+1 /\ U=256*x /\ 100*N.of_nat ka+100<=U /\ (16*highG+8640<Z.of_N U)%Z.
Proof.
 unfold highT in T. rewrite !andb_true_iff in T. destruct T as ((((T0 & _) & _) & _) & F). apply Nat.leb_le in T0.
 destruct (u_three ka) as (v & V). destruct (u_big ka ltac:(lia)) as (x & X). exists v,x. split;[exact V|]. split;[exact X|]. split;[apply lin_u;lia|].
 unfold famT in F. rewrite !andb_true_iff in F. destruct F as ((((_ & Ab) & _) & _) & _). apply Z.ltb_lt in Ab.
 pose proof (N.pow_le_mono_r 4 (N.of_nat L) (N.of_nat ka) ltac:(lia) ltac:(lia)). unfold U. lia.
Qed.
Lemma s_ex : exists s,(15*Z.of_N s=5960*Z.of_N U+highG)%Z.
Proof.
 destruct u_facts as (v & x & V & _). exists (Z.to_N (1192*Z.of_N v+(5960+highG)/15)).
 assert (D:((5960+highG)=15*((5960+highG)/15))%Z) by (vm_compute;reflexivity).
 assert (P:(0<=(5960+highG)/15)%Z) by (vm_compute;discriminate). rewrite Z2N.id by lia. lia.
Qed.
Lemma res_is s w : (15*Z.of_N s=5960*Z.of_N U+highG)%Z -> (w<=ka+15)%nat -> upper_res ka 9 0 w=((-Z.of_N s) mod Z.of_N (p4 w))%Z.
Proof.
 intros E W. unfold upper_res. rewrite Yq9,!p4ZN. fold U.
 assert (exists q,(2^30*Z.of_N U=Z.of_N (p4 w)*q)%Z) as (q & Q).
 { exists (Z.of_N (p4 (ka+15-w))). change (2^30)%Z with (Z.of_N (p4 15)). unfold U. rewrite <-!N2Z.inj_mul,<-!p4_add. do 3 f_equal. lia. }
 rewrite <-p4ZN. rewrite (lin3e488_res.residue15 w (-Z.of_N s)%Z (-(5960*Z.of_N U+115+273537564925*(1479*2^30*(87+30*Z.of_N U))))%Z (273537564925*1479*30*q)%Z).
 - f_equal. ring.
 - rewrite p4ZN. unfold highG,highC in E.
   replace (Z.of_N (p4 w)*(273537564925*1479*30*q))%Z with (273537564925*1479*30*(Z.of_N (p4 w)*q))%Z by ring. rewrite <-Q. lia.
Qed.
Theorem high_three : upper_res ka 9 0 1=3%Z.
Proof.
 destruct s_ex as (s & Hs). destruct u_facts as (v & x & V & X & _). rewrite (res_is s 1 Hs ltac:(lia)). change (Z.of_N (p4 1)) with 4%Z.
 assert (G:highG=(4*(highG/4)+3)%Z) by (vm_compute;reflexivity). symmetry.
 pose proof (Z.div_mod (-Z.of_N s) 4 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (-Z.of_N s) 4 ltac:(lia)) as B.
 set (g:=(highG/4)%Z) in *. clearbody g. lia.
Qed.
Theorem high_all : high_test ka 9 0 (ka+9)=(true,true).
Proof.
 destruct s_ex as (s & Hs). destruct u_facts as (v & x & V & X & Lu & Gu).
 pose proof T as T'. unfold highT in T'. rewrite !andb_true_iff in T'. destruct T' as ((((T0 & F1) & F2) & F3) & F4). apply Nat.leb_le in T0.
 assert (Gm:highG=(256*(highG/256)+115)%Z) by (vm_compute;reflexivity). assert (Gp:(0<=highG)%Z) by (vm_compute;discriminate).
 assert (S256:exists h,s=256*h+93).
 { exists (s/256). pose proof (N.div_mod s 256 ltac:(lia)) as D. pose proof (N.mod_lt s 256 ltac:(lia)). set (g:=(highG/256)%Z) in *. clearbody g. lia. }
 destruct S256 as (h & Sh). assert (Su:s<=399*U) by lia. assert (Sl:397*U<=s) by lia.
 assert (M1:p4 (S (ka+9))=1048576*U). { replace (S (ka+9)) with (10+ka)%nat by lia. rewrite p4_add. reflexivity. }
 assert (M2:p4 (S (S (ka+9)))=4194304*U) by (rewrite pow4_S,M1;lia).
 pose proof (res_is s (S (ka+9)) Hs ltac:(lia)) as Rc. set (G:=highG) in *. clearbody G. clear Gm.
 assert (Pz:high_size ka=Z.of_N (184*v+48)).
 { unfold high_size. rewrite p4ZN. fold U. rewrite V. replace (Z.of_N (3*v+1)-1)%Z with (Z.of_N v*3)%Z by lia. rewrite Z.div_mul by lia. lia. }
 assert (C:upper_res ka 9 0 (S (ka+9))=Z.of_N (1048576*U-s)).
 { rewrite Rc,M1. symmetry. apply (Z.mod_unique _ _ (-1)%Z);[left;lia|lia]. }
 unfold high_test. rewrite Pz,C,N2Z.id. f_equal.
 - set (y:=s+35-184*U). assert (Yb:y+184*U=s+35) by (clear - Sl;lia). clearbody y. assert (Hy:(15*Z.of_N y=3200*Z.of_N U+G+525)%Z) by (clear - Yb Hs Gp Gu;lia).
   assert (Y128:y mod 256=128). { replace y with (128+(h-184*x)*256) by lia. rewrite N.Div0.mod_add. reflexivity. }
   assert (C4:(Z.of_N (1048576*U-s) mod 4=3)%Z).
   { symmetry. apply (Z.mod_unique _ _ (Z.of_N (262144*U-64*h-24))%Z);[left;lia|lia]. }
   assert (Ey:Z.to_N ((-12-3*Z.of_N (184*v+48)+4-(Z.of_N (1048576*U-s)-Z.of_N (1048576*U-s) mod 4)) mod mZ (ka+9))=y).
   { rewrite C4. unfold mZ. replace (4^Z.of_nat (S (ka+9)))%Z with (Z.of_N (1048576*U)) by (rewrite <-M1,N2Z.inj_pow,nat_N_Z;reflexivity).
     rewrite <-(N2Z.id y). f_equal. symmetry. apply (Z.mod_unique _ _ (-1)%Z);[left;lia|lia]. }
   unfold land_number. rewrite Ey,C4. change (3=?3)%Z with true.
   assert (Y4:y mod 4=0). { pose proof (N.div_mod y 256 ltac:(lia)) as D. rewrite Y128 in D. rewrite D. replace (256*(y/256)+128) with ((64*(y/256)+32)*4) by lia. apply N.Div0.mod_mul. }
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
   rewrite Ed. unfold merge_number. rewrite !M2. cbv zeta.
   replace (4194304*U-(4194304*U-y)) with y by (clear - Yu;lia). rewrite (N.mod_small y) by (clear - Yu Lu;lia).
   assert (Y4:y mod 4=0). { rewrite Yq. apply N.Div0.mod_mul. }
   assert (O1:okW (lowW y (S (ka+9)))) by (apply (fam_ok (-(4*G+2160)) L ka);[exact F3|exact Ka|exists 12800%Z;rewrite p4ZN;fold U;clear - Hy;lia|clear;lia]).
   assert (O2:okW (lowW (4*y) (ka+9+1))) by (apply (fam_ok (-(16*G+8640)) L ka);[exact F4|exact Ka|exists 51200%Z;rewrite p4ZN;fold U;clear - Hy;lia|clear;lia]).
   rewrite (win_ok y (S (ka+9)) (4*(184*v+48+1)) _ M2 Y4 O1) by (clear - Yu V Lu;lia). rewrite (okb_of _ O2).
   assert (P9:p4 (ka+9)=262144*U) by (rewrite Nat.add_comm,p4_add;reflexivity). assert (P5:p4 (ka+5)=1024*U) by (rewrite Nat.add_comm,p4_add;reflexivity).
   rewrite P9,P5. rewrite (N.div_small y) by (clear - Yu Lu;lia). change (0 mod 4=?3) with false.
   assert (D4:(4194304*U-y) mod 4=0). { replace (4194304*U-y) with ((1048576*U+184*U-s-36)*4) by (clear - Yb Yu Su Lu;lia). apply N.Div0.mod_mul. }
   rewrite D4. destruct (N.eqb_spec (4194304*U-y) 0) as [Z0|_];[exfalso;clear - Z0 Yu Lu;lia|].
   repeat (apply andb_true_iff;split);try reflexivity;try (apply Nat.leb_le;clear;lia);apply N.leb_le;clear - V Lu;lia.
Qed.
End High.
