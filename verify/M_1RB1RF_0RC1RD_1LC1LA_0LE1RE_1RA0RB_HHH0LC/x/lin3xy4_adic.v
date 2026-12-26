(* lin3xy4_adic (stage lin3xy4): THE PRICES OF EVERY ROW ARE PINNED 2-ADICALLY.
     cT k i (lin3e39_inst) is the fixed point of the row map of index i modulo 2^(16 a), 16 a <= pK k (fixed_all);
     lam_two  : 2^(16 * 2^i) divides lamT i;
     row_two_adic : every value of row j at age u, mark i, is cT k (S j) modulo 2^V, V <= 16 a <= pK k and V <= 16 * 2^(S j) * (u - i) (the root: lin3xx1_rest.value_two_adic);
     wd_fix, wd_cone : 3 cT k i + Wd k i = 0 modulo 2^V, and against P = PL k (S i): Wd = 0 mod 3, 19 P <= Wd <= P^2;  size_at, size_top : P in closed form.
   Pure integers.  No level cap, no width. *)
From Coq Require Import Arith ZArith NArith Lia Znumtheory.
From L3 Require lin3xx0_contact lin3xx0_root lin3ex5_tie lin3e35_hcr lin3e35_kap lin3e38_k2 lin3e38_lvl lin3e39_inst lin3e39_sz lin3e42_fast lin3e83_law lin3e27_geo lin3e573_order lin3e555_order lin3e41_tow lin3xu0_row lin3e20_zone lin3e35_hcr lin3xx1_num.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation cT := lin3e39_inst.cT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation pK := lin3e83_law.pK.
Lemma cT0 k : (3<=k)%nat -> 3*cT k 0+1192*4^Z.of_nat k+23=0.
Proof. intro K. change (cT k 0) with (lin3e38_k2.c2z k). unfold lin3e38_k2.c2z. pose proof (lin3e35_hcr.lK_Z k ltac:(lia)) as E. lia. Qed.
Theorem fixed_base k a : (7<=k)%nat -> 0<=a -> 16*a<=pK k -> (2^(16*a) | kapT k 0+(lamT 0-1)*cT k 0).
Proof.
 intros K A Ra. change (kapT k 0) with (lin3e38_k2.kap2K k). change (lamT 0) with lin3e27_geo.lam2. set (c:=cT k 0). pose proof (cT0 k ltac:(lia)) as C0. fold c in C0.
 destruct (lin3xx0_contact.kap_lin k c ltac:(lia)) as (CON & Con & Kl). rewrite Kl. apply Z.divide_mul_r.
 pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu.
 assert (Pb:Z.of_nat (lin3e35_kap.PbK k)=pK k+1) by (unfold lin3e35_kap.PbK,lin3e83_law.pK;lia).
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=2*pK k+2) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 assert (Cr:lin3e35_hcr.crK k=1020*2^Z.of_nat (lin3e35_kap.PbK k)+17170*4^Z.of_nat k-1819) by reflexivity.
 pose proof (lin3xx0_contact.ident c _ _ _ _ _ _ CON _ Con Pu Cr) as Q.
 set (B:=12240*4^Z.of_nat (S (lin3e35_kap.PK k))+2040*4^Z.of_nat (S (2*lin3e35_kap.PK k+3))-510*4^Z.of_nat (S (2*lin3e35_kap.PK k+4))+30600*2^Z.of_nat (lin3e35_kap.PbK k)) in *.
 assert (Big:(2^(16*a) | B)).
 { assert (G:forall n,16*a<=2*n -> 0<=n -> (2^(16*a) | 4^n)) by (intros n H N;rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   unfold B. apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|];apply Z.divide_mul_r.
   - apply G;lia. - apply G;lia. - apply G;lia. - apply lin3ex5_tie.pow2_div. lia. }
 apply (Gauss _ 3);[|apply lin3xx0_root.odd_rel;[lia|reflexivity]].
 assert (E:3*(255*(c-4-CON)+10*lin3e35_hcr.crK k)=B) by lia. rewrite E. exact Big.
Qed.
Theorem fixed_all k a : (7<=k)%nat -> 0<=a -> 16*a<=pK k -> forall i,(2^(16*a) | kapT k i+(lamT i-1)*cT k i).
Proof.
 intros K A Ra. induction i as [|i IH];[exact (fixed_base k a K A Ra)|].
 change (2^(16*a) | lin3e39_inst.kapLv (lamT i) (kapT k i) (PL k (S i))+(lin3e27_geo.lamNext (lamT i)-1)*(4+lin3e39_sz.CONL (PL k (S i))+10*cT k i)).
 generalize dependent (PL k (S i)). generalize dependent (cT k i). generalize dependent (kapT k i). generalize dependent (lamT i). intros l kp c IH n.
 rewrite lin3e39_inst.kapLv_form. apply Z.divide_mul_r. generalize (lin3e39_sz.CONL n). intro N.
 replace ((l-1)*(4+N+10*c-4-N)+10*kp) with (10*(kp+(l-1)*c)) by ring.
 apply Z.divide_mul_r. exact IH.
Qed.
Lemma lam_two i : (2^(16*2^Z.of_nat i) | lamT i).
Proof.
 induction i as [|i IH].
 - change (2^16 | lin3e27_geo.lam2). exists 1042441. reflexivity.
 - change (lamT (S i)) with ((lamT i*lin3e27_geo.muL (lamT i))^2). destruct IH as (q & E). set (D:=2^(16*2^Z.of_nat i)) in *.
   assert (T:2^(16*2^Z.of_nat (S i))=D*D) by (unfold D;rewrite <-Z.pow_add_r by (pose proof (Z.pow_nonneg 2 (Z.of_nat i) ltac:(lia));lia);f_equal;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring).
   rewrite T. exists ((q*lin3e27_geo.muL (lamT i))^2). rewrite E at 1. ring.
Qed.
Lemma lam_even i : Z.odd (lamT i-1)=true.
Proof.
 destruct (lam_two i) as (q & E). assert (P0:0<2^Z.of_nat i) by (apply Z.pow_pos_nonneg;lia). replace (16*2^Z.of_nat i) with (Z.succ (16*2^Z.of_nat i-1)) in E by lia. rewrite Z.pow_succ_r in E by lia.
 rewrite E. replace (q*(2*2^(16*2^Z.of_nat i-1))-1) with (2*(q*2^(16*2^Z.of_nat i-1)-1)+1) by ring. rewrite Z.odd_add,Z.odd_mul. reflexivity.
Qed.
Theorem row_two_adic k j u i a V : (7<=k)%nat -> (j+4<=k)%nat -> (i<=u)%nat -> 0<=V<=16*a -> 16*a<=pK k -> V<=16*2^Z.of_nat (S j)*Z.of_nat (u-i) ->
 (2^V | lin3e573_order.valueAt (lin3xu0_row.rD k j) (lin3xu0_row.rR k j) u i-cT k (S j)).
Proof.
 intros K J I (V0 & Va) Ra Vl. set (d:=lin3xu0_row.rD k j). set (r:=lin3xu0_row.rR k j). set (v:=lin3e573_order.valueAt d r u i).
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (proj1 (proj1 Pl)) as D. fold d in D.
 pose proof (lin3e573_order.mass_mark d r u i D I) as M. fold v in M. unfold lin3e573_order.capital,lin3e27_geo.vL in M. assert (El:lin3e41_tow.dlam d=lamT (S j)) by exact (lin3xu0_row.row_lam k j K J). assert (Ek:lin3e41_tow.dkap d=kapT k (S j)) by exact (lin3xu0_row.row_kap k j K J). rewrite El,Ek in M. unfold lin3e555_order.gainAt in M.
 assert (Dv:(2^V | (lamT (S j)-1)*v+kapT k (S j))).
 { rewrite M. apply Z.divide_mul_l,Z.divide_mul_r. destruct (lam_two (S j)) as (q & E). rewrite E,Z.pow_mul_l,<-Z.pow_mul_r by (try apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia).
   apply Z.divide_mul_r. apply lin3ex5_tie.pow2_div. lia. }
 assert (Dc:(2^V | kapT k (S j)+(lamT (S j)-1)*cT k (S j))) by (apply (Z.divide_trans _ (2^(16*a)));[apply lin3ex5_tie.pow2_div;lia|exact (fixed_all k a K ltac:(lia) Ra (S j))]).
 apply (Gauss _ (lamT (S j)-1));[|apply lin3xx0_root.odd_rel;[lia|apply lam_even]].
 revert Dv Dc. clear. generalize (lamT (S j)) (kapT k (S j)) (cT k (S j)) v. intros l kp c w Dv Dc.
 replace ((l-1)*(w-c)) with (((l-1)*w+kp)-(kp+(l-1)*c)) by ring. apply Z.divide_sub_r;[exact Dv|exact Dc].
Qed.
(* THE FIXED POINT AGAINST THE SIZE.  coarse part of CONL: its powers of four are 0 modulo 2^V *)
Definition Wd k : nat->Z := fix go i := match i with O => 1192*4^Z.of_nat k+23 | S i' => 10*go i'-54*Z.of_nat (PL k (S i'))-51 end.
Theorem wd_fix k V : (7<=k)%nat -> 0<=V -> V<=2*Z.of_nat (lin3e35_kap.PK k) -> forall i,(2^V | 3*cT k i+Wd k i).
Proof.
 intros K V0 Vp. induction i as [|i IH].
 - cbn [Wd]. pose proof (cT0 k ltac:(lia)) as E. replace (3*cT k 0+(1192*4^Z.of_nat k+23)) with 0 by lia. apply Z.divide_0_r.
 - change (2^V | 3*(4+lin3e39_sz.CONL (PL k (S i))+10*cT k i)+(10*Wd k i-54*Z.of_nat (PL k (S i))-51)). generalize dependent (Wd k i). generalize dependent (cT k i). intros c w IH.
   set (n:=PL k (S i)).
   assert (Pn:(lin3e35_kap.PK k<=n)%nat) by (unfold n;clear;induction i as [|i IH];[cbn;unfold lin3e20_zone.Pnx;lia|change (PL k (S (S i))) with (lin3e20_zone.Pnx (PL k (S i)));unfold lin3e20_zone.Pnx;lia]).
   pose proof (lin3e39_sz.CON_R n (proj1 (lin3e42_fast.regA_PL k (S i) ltac:(lia))) (proj1 (proj2 (lin3e42_fast.regA_PL k (S i) ltac:(lia)))) (proj2 (proj2 (lin3e42_fast.regA_PL k (S i) ltac:(lia))))) as Cn.
   assert (G:forall q,(n<=q)%nat -> (2^V | 4^Z.of_nat q)) by (intros q Q;rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   replace (3*(4+lin3e39_sz.CONL n+10*c)+(10*w-54*Z.of_nat n-51)) with (10*(3*c+w)+(-(48)*4^Z.of_nat (S n)-8*4^Z.of_nat (S (2*n+3))+2*4^Z.of_nat (S (2*n+4)))) by lia.
   apply Z.divide_add_r;[apply Z.divide_mul_r;exact IH|]. apply Z.divide_add_r;[apply Z.divide_sub_r|];apply Z.divide_mul_r;apply G;lia.
Qed.
Theorem size_at k i : (3<=k)%nat -> 3*Z.of_nat (PL k i)+8=4^Z.of_nat i*(46*4^Z.of_nat k-8).
Proof.
 intro K. induction i as [|i IH].
 - pose proof (lin3e38_k2.P_u k ltac:(lia)) as Pu. change (PL k 0) with (lin3e35_kap.PK k). change (4^Z.of_nat 0) with 1. lia.
 - change (PL k (S i)) with (lin3e20_zone.Pnx (PL k i)). unfold lin3e20_zone.Pnx. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Theorem wd_cone k : (7<=k)%nat -> forall i,let P:=Z.of_nat (PL k (S i)) in (exists m,0<=m /\ Wd k i=3*m) /\ 19*P<=Wd k i /\ Wd k i<=P*P /\ 1000<=P.
Proof.
 intro K. induction i as [|i IH];intro P.
 - pose proof (size_at k 1 ltac:(lia)) as S1. change (4^Z.of_nat 1) with 4 in S1. fold P in S1. set (u:=4^Z.of_nat k) in *.
   assert (U:16384<=u) by (unfold u;change 16384 with (4^7);apply Z.pow_le_mono_r;lia).
   destruct (lin3xx1_num.four_mod3 (Z.of_nat k) ltac:(lia)) as (y & Ey). fold u in Ey. cbn [Wd]. fold u.
   assert (P1:1192*u+23<=P*P) by (apply (Z.le_trans _ (2000*P));[lia|apply Z.mul_le_mono_nonneg_r;lia]).
   split;[exists (1192*y+405);lia|]. lia.
 - cbv zeta in IH. destruct IH as ((m & M0 & Em) & A & B & C). revert Em A B. change (Wd k (S i)) with (10*Wd k i-54*Z.of_nat (PL k (S i))-51). generalize (Wd k i). intros w Em A B.
   assert (E:P=4*Z.of_nat (PL k (S i))+8) by (unfold P;change (PL k (S (S i))) with (lin3e20_zone.Pnx (PL k (S i)));unfold lin3e20_zone.Pnx;lia).
   set (p:=Z.of_nat (PL k (S i))) in *. split;[exists (10*m-18*p-17);lia|]. split;[lia|]. split;[|lia]. rewrite E. lia.
Qed.
Theorem size_top k i : (3<=k)%nat -> Z.of_nat (PL k i)<=2^(2*(Z.of_nat k+Z.of_nat i)+4).
Proof.
 intro K. pose proof (size_at k i K) as E. rewrite Z.pow_add_r,Z.pow_mul_r by lia. change (2^2) with 4. change (2^4) with 16. rewrite Z.pow_add_r by lia.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia)). pose proof (Z.pow_pos_nonneg 4 (Z.of_nat i) ltac:(lia) ltac:(lia)).
 replace (4^Z.of_nat i*(46*4^Z.of_nat k-8)) with (46*(4^Z.of_nat k*4^Z.of_nat i)-8*4^Z.of_nat i) in E by ring.
 assert (0<=4^Z.of_nat k*4^Z.of_nat i) by (apply Z.mul_nonneg_nonneg;lia). lia.
Qed.
