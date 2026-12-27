(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import e110_to_h08_path e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e20_to_ex5_tie e229_to_e302_slope e232_to_e493_land
 e246_to_h10_exit e26_to_e485_digits e27_to_e28_merge e30_to_e40_chk e343_to_e695_law e38_to_e772_index e39_to_e365_tight e39_to_w08_pow
 e445_to_i49_final e448_to_f23_slots e499_to_e512_hit e516_to_e715_compare e713_to_e722_cap e774_to_xu8_good e775_law_to_law e775_to_xu2_fall
 e83_to_e89_tokj exd_to_xx0_root exw_to_xz3_num i24_to_x05_three w22_to_xh1_guard x11_to_xx1_num xd0_to_zg_restnum xf1_to_xz3_deep xs7_to_xw4_visit
 xv7_to_ya6_class.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3xy4_adic.
(* The prices of every row are pinned 2-adically.
     cT k i (lin3e39_inst) is the fixed point of the row map of index i modulo 2^(16 a), 16 a <= pK k (fixed_all);
     lam_two  : 2^(16 * 2^i) divides lamT i;
     row_two_adic : every value of row j at age u, mark i, is cT k (S j) modulo 2^V, V <= 16 a <= pK k and V <= 16 * 2^(S j) * (u - i) (the root: lin3xx1_rest.value_two_adic);
     wd_fix, wd_cone : 3 cT k i + Wd k i = 0 modulo 2^V, and against P = PL k (S i): Wd = 0 mod 3, 19 P <= Wd <= P^2;  size_at, size_top : P in closed form.
   Pure integers. *)
Import Znumtheory.
Local Open Scope Z_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation kapT := lin3e39_inst.kapT.
Local Notation cT := lin3e39_inst.cT.
Local Notation PL := lin3e38_lvl.PL.
Local Notation pK := lin3e83_law.pK.
Lemma cT0 k : (3<=k)%nat -> 3*cT k 0+1192*4^Z.of_nat k+23=0.
Proof. intro K. change (cT k 0) with (lin3e38_k2.c2z k). unfold lin3e38_k2.c2z. pose proof (lin3e35_hcr.lK_Z k ltac:(lia)) as E. lia. Qed.
Theorem fixed_base k a : (6<=k)%nat -> 0<=a -> 16*a<=pK k -> (2^(16*a) | kapT k 0+(lamT 0-1)*cT k 0).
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
 { assert (G:forall n,16*a<=2*n -> 0<=n -> (2^(16*a) | 4^n)) by (intros n H N;rewrite lin3xx0_root.pow4_two by (clear - N;lia);apply lin3ex5_tie.pow2_div;(clear - A H;lia)).
   unfold B. apply Z.divide_add_r;[apply Z.divide_sub_r;[apply Z.divide_add_r|]|];apply Z.divide_mul_r.
   - apply G;lia. - apply G;(clear - A C0 PKz Pb Pu Ra c;lia). - apply G;lia. - apply lin3ex5_tie.pow2_div. lia. }
 apply (Gauss _ 3);[|apply lin3xx0_root.odd_rel;[(clear - A B Big C0 PKz Pb Pu Ra c;lia)|reflexivity]].
 assert (E:3*(255*(c-4-CON)+10*lin3e35_hcr.crK k)=B) by (clear - B Big C0 PKz Pb Pu Q c;lia). rewrite E. exact Big.
Qed.
Theorem fixed_all k a : (6<=k)%nat -> 0<=a -> 16*a<=pK k -> forall i,(2^(16*a) | kapT k i+(lamT i-1)*cT k i).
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
   assert (T:2^(16*2^Z.of_nat (S i))=D*D) by (unfold D;rewrite <-Z.pow_add_r by (pose proof (Z.pow_nonneg 2 (Z.of_nat i) ltac:(clear;lia));(clear;lia));f_equal;rewrite Nat2Z.inj_succ,Z.pow_succ_r by (clear;lia);ring).
   rewrite T. exists ((q*lin3e27_geo.muL (lamT i))^2). rewrite E at 1. ring.
Qed.
Lemma lam_even i : Z.odd (lamT i-1)=true.
Proof.
 destruct (lam_two i) as (q & E). assert (P0:0<2^Z.of_nat i) by (apply Z.pow_pos_nonneg;lia). replace (16*2^Z.of_nat i) with (Z.succ (16*2^Z.of_nat i-1)) in E by lia. rewrite Z.pow_succ_r in E by lia.
 rewrite E. replace (q*(2*2^(16*2^Z.of_nat i-1))-1) with (2*(q*2^(16*2^Z.of_nat i-1)-1)+1) by ring. rewrite Z.odd_add,Z.odd_mul. reflexivity.
Qed.
Theorem row_two_adic k j u i a V : (6<=k)%nat -> (j+4<=k)%nat -> (i<=u)%nat -> 0<=V<=16*a -> 16*a<=pK k -> V<=16*2^Z.of_nat (S j)*Z.of_nat (u-i) ->
 (2^V | lin3e573_order.valueAt (lin3xu0_row.rD k j) (lin3xu0_row.rR k j) u i-cT k (S j)).
Proof.
 intros K J I (V0 & Va) Ra Vl. set (d:=lin3xu0_row.rD k j). set (r:=lin3xu0_row.rR k j). set (v:=lin3e573_order.valueAt d r u i).
 pose proof (lin3xu0_row.row_plain k j K J) as Pl. pose proof (proj1 (proj1 Pl)) as D. fold d in D.
 pose proof (lin3e573_order.mass_mark d r u i D I) as M. fold v in M. unfold lin3e573_order.capital,lin3e27_geo.vL in M. assert (El:lin3e41_tow.dlam d=lamT (S j)) by exact (lin3xu0_row.row_lam k j K J). assert (Ek:lin3e41_tow.dkap d=kapT k (S j)) by exact (lin3xu0_row.row_kap k j K J). rewrite El,Ek in M. unfold lin3e555_order.gainAt in M.
 assert (Dv:(2^V | (lamT (S j)-1)*v+kapT k (S j))).
 { rewrite M. apply Z.divide_mul_l,Z.divide_mul_r. destruct (lam_two (S j)) as (q & E). rewrite E,Z.pow_mul_l,<-Z.pow_mul_r by (try apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;(clear - V0 Vl;lia)).
   apply Z.divide_mul_r. apply lin3ex5_tie.pow2_div. lia. }
 assert (Dc:(2^V | kapT k (S j)+(lamT (S j)-1)*cT k (S j))) by (apply (Z.divide_trans _ (2^(16*a)));[apply lin3ex5_tie.pow2_div;(clear - Dv V0 Va v;lia)|exact (fixed_all k a K ltac:(clear - Dv V0 Va v;lia) Ra (S j))]).
 apply (Gauss _ (lamT (S j)-1));[|apply lin3xx0_root.odd_rel;[lia|apply lam_even]].
 revert Dv Dc. clear. generalize (lamT (S j)) (kapT k (S j)) (cT k (S j)) v. intros l kp c w Dv Dc.
 replace ((l-1)*(w-c)) with (((l-1)*w+kp)-(kp+(l-1)*c)) by ring. apply Z.divide_sub_r;[exact Dv|exact Dc].
Qed.
(* The fixed point against the size.  coarse part of conl: its powers of four are 0 modulo 2^V *)
Definition Wd k : nat->Z := fix go i := match i with O => 1192*4^Z.of_nat k+23 | S i' => 10*go i'-54*Z.of_nat (PL k (S i'))-51 end.
Theorem wd_fix k V : (6<=k)%nat -> 0<=V -> V<=2*Z.of_nat (lin3e35_kap.PK k) -> forall i,(2^V | 3*cT k i+Wd k i).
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
Theorem wd_cone k : (6<=k)%nat -> forall i,let P:=Z.of_nat (PL k (S i)) in (exists m,0<=m /\ Wd k i=3*m) /\ 19*P<=Wd k i /\ Wd k i<=P*P /\ 1000<=P.
Proof.
 intro K. induction i as [|i IH];intro P.
 - pose proof (size_at k 1 ltac:(lia)) as S1. change (4^Z.of_nat 1) with 4 in S1. fold P in S1. set (u:=4^Z.of_nat k) in *.
   assert (U:4096<=u) by (unfold u;change 4096 with (4^6);apply Z.pow_le_mono_r;lia).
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
 assert (0<=4^Z.of_nat k*4^Z.of_nat i) by (apply Z.mul_nonneg_nonneg;(clear - H H0;lia)). lia.
Qed.
End lin3xy4_adic.

Module lin3xy4_rest.
(* The thin set misses the rest of the fee at any row, by its 2-adic residue (thinL_none, thin7_none), and the rest in closed form (restForm, rest_form).
   Pure integers, no machine. *)
Import Znumtheory lin3e20_zone lin3e35_kap lin3e223_place lin3e671_law lin3e668_law lin3e557_fields lin3e9_inv lin3e9_unit lin3e27_merge lin3b1_jump
 lin3xx1_num.
Local Open Scope Z_scope.
Section Thin.
Variables (P n n1:nat) (Kc h g1 B0:Z).
Local Notation Nc := (Kc-18*Z.of_nat P-20).
Hypotheses (Hq:(n<=2*P+2)%nat) (Kc0:0<Kc) (Hu:exists m,13<=m /\ Nc=3*m+1) (H0:0<=h) (HV:h<=Z.of_nat (S n))
 (Hd:(2^(2*h) | 3*g1+Kc)) (Hg:0<g1)
 (Hn:B0=8*Z.of_N (LpN n)-6*Z.of_nat P-4)
 (Hs:12*lin3xw8b_num.thinF P+4*Kc+5000<2^(2*h)).
Local Notation D := (2^(2*h)).
Local Notation F := (lin3xw8b_num.thinF P).
Local Notation R := (3*g1+Kc).
Local Notation Q := (4^Z.of_nat (S n)).
Lemma dQ : (D | Q).
Proof. rewrite Z.pow_mul_r by lia. change (2^2) with 4. replace (Z.of_nat (S n)) with (h+(Z.of_nat (S n)-h)) by ring. rewrite Z.pow_add_r by lia. apply Z.divide_mul_l,Z.divide_refl. Qed.
Lemma need3 : 3*B0=8*Q-8-18*Z.of_nat P-12.
Proof. rewrite Hn. pose proof (lp3 n). lia. Qed.
Lemma win_a : ~(g1<F).
Proof. intro L. pose proof (lin3xw8b_num.low_F P 0 ltac:(lia)) as (F0 & _). destruct Hu as (m & M & Em). pose proof (div_small D R ltac:(lia) Hd ltac:(lia)). clear - H Hd Hg Kc0;lia. Qed.
Lemma win_b : ~(-F<B0-g1<2*F).
Proof.
 intro B. pose proof need3 as N3. pose proof (lin3xw8b_num.low_F P 0 ltac:(lia)) as (F0 & _). destruct Hu as (m & M & Em).
 assert (Dv:(D | 8*Q-R)) by (apply Z.divide_sub_r;[apply Z.divide_mul_r,dQ|exact Hd]).
 pose proof (div_small D _ ltac:(lia) Dv ltac:(lia)). lia.
Qed.
Lemma win_c w : (w<=n)%nat ->
 ((w<=n1)%nat /\ -13<lin3xw8b_num.eL B0 (Z.to_N g1) w<lin3xw8b_num.lowW w) \/ lin3xw8b_num.midW w (lin3xw8b_num.eL B0 (Z.to_N g1) w) -> False.
Proof.
 intros W Ws. pose proof need3 as N3. destruct (lin3xw8b_num.low_F P w (Nat.le_trans _ _ _ W Hq)) as (F0 & Lw). destruct Hu as (m & M & Em).
 pose proof (lp3 w) as Lp. set (Y:=4^Z.of_nat (S w)) in *. destruct (four_mod3 (Z.of_nat (S w)) ltac:(clear - Hd;lia)) as (y & Ey). fold Y in Ey.
 assert (Y0:0<Y) by (apply Z.pow_pos_nonneg;lia).
 assert (Ew:3*lin3xw8b_num.eL B0 (Z.to_N g1) w=R+8*Y-8*Q-Nc-8) by (unfold lin3xw8b_num.eL;rewrite Z2N.id by lia;lia).
 assert (Dz:(D | 3*lin3xw8b_num.eL B0 (Z.to_N g1) w-8*Y+Nc+8)).
 { replace (3*lin3xw8b_num.eL B0 (Z.to_N g1) w-8*Y+Nc+8) with (R-8*Q) by lia. apply Z.divide_sub_r;[exact Hd|apply Z.divide_mul_r,dQ]. }
 set (e:=lin3xw8b_num.eL B0 (Z.to_N g1) w) in *. unfold lin3xw8b_num.lowW,lin3xw8b_num.midW in *. fold e in Ws.
 destruct (tri h (Z.of_nat (S w)) H0 ltac:(lia)) as [T|[T|T]];fold Y in T.
 - assert (Dy:(D | 3*e+Nc+8)) by (replace (3*e+Nc+8) with ((3*e-8*Y+Nc+8)+8*Y) by ring;apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,T]).
   destruct Ws as [(_ & A & B)|(A & B)].
   + pose proof (div_small D _ ltac:(lia) Dy ltac:(lia)). lia.
   + assert (Dy2:(D | 3*(e-Y+1)+Nc+5)) by (replace (3*(e-Y+1)+Nc+5) with ((3*e+Nc+8)-3*Y) by ring;apply Z.divide_sub_r;[exact Dy|apply Z.divide_mul_r,T]).
     pose proof (div_small D _ ltac:(clear - Dy Dy2 Dz Em F0 Hd Hs Kc0 T Y e;lia) Dy2 ltac:(clear - A B Dy Dy2 Dz Em F0 Hd Hq Hs Kc0 Lp Lw M T W Y e;lia)). lia.
 - destruct Ws as [(_ & A & B)|(A & B)].
   + assert (Dy:(D | 3*e+Nc+8)) by (replace (3*e+Nc+8) with ((3*e-8*Y+Nc+8)+2*D) by lia;apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,Z.divide_refl]).
     pose proof (div_small D _ ltac:(clear - Dy Dz Em F0 Hd Hs Kc0 Lp T Y e;lia) Dy ltac:(clear - A B Dy Dz Em Ew F0 Hd Hn Hq Hs Kc0 Lp Lw M N3 T Y e;lia)). lia.
   + assert (Dy:(D | 3*e+Nc+8)) by (replace (3*e+Nc+8) with ((3*e-8*Y+Nc+8)+2*D) by (clear - Dz Hd Hn N3 T Y e;lia);apply Z.divide_add_r;[exact Dz|apply Z.divide_mul_r,Z.divide_refl]).
     assert (Dy2:(D | 3*(e-Y+1)+Nc+5+3*Y)) by (replace (3*(e-Y+1)+Nc+5+3*Y) with (3*e+Nc+8) by ring;exact Dy).
     pose proof (div_small D _ ltac:(lia) Dy2 ltac:(lia)). lia.
 - destruct Ws as [(_ & A & B)|(A & B)].
   + pose proof (div_small D _ ltac:(lia) Dz ltac:(lia)). lia.
   + pose proof (div_small D _ ltac:(clear - Dz Em Ew F0 Hd Hs Kc0 Lp Y e;lia) Dz ltac:(clear - A B Dz Em Ey F0 Hd Hq Hs Kc0 Lp Lw M T W Y e;lia)). lia.
Qed.
Theorem thinL_none : ~lin3xw8b_num.thinL P n n1 B0 (Z.to_N g1).
Proof.
 unfold lin3xw8b_num.thinL. rewrite Z2N.id by lia. intros [A|[B|(w & _ & W & _ & Ws)]].
 - exact (win_a A).
 - exact (win_b B).
 - exact (win_c w W Ws).
Qed.
End Thin.
Theorem thin7_none P Kc h g1 : 0<Kc -> (exists m,13<=m /\ Kc-18*Z.of_nat P-20=3*m+1) -> 0<=h -> 2*h<=2*Z.of_nat P+5 -> (2^(2*h) | 3*g1+Kc) -> 0<g1 ->
 lin3xw8_pick.needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4 -> 12*lin3xw8b_num.thinF P+4*Kc+5000<2^(2*h) -> ~lin3xw8b_num.thin7 P (Z.to_N g1).
Proof. intros K0 Hu H0 HV Hd Hg Hn Hs. exact (thinL_none P (2*P+2) (2*P+1) Kc h g1 (lin3xw8_pick.needR P) (le_n _) K0 Hu H0 ltac:(clear - HV Hd;lia) Hd Hg Hn Hs). Qed.
Lemma seek_neg p T v : T<0 -> lin3e775_clock.seek (S p) T v=(S p,T,v).
Proof. intro H. cbn [lin3e775_clock.seek]. destruct (Z.ltb_spec T 0);[reflexivity|lia]. Qed.
Lemma seek_any n T v : (1<=n)%nat -> T<0 -> lin3e775_clock.seek n T v=(n,T,v).
Proof. intros N H. destruct n as [|p];[lia|exact (seek_neg p T v H)]. Qed.
Local Notation scale := lin3e774_residue.scale.
Section Rest.
Variables (P:nat) (x b c:Z).
Hypotheses (RA:lin3e42_fast.RegA P) (M4:(P mod 4=0)%nat) (B0:0<=b) (C0:0<=c) (X0:0<=x).
Local Notation X := (4^Z.of_nat P).
Definition restForm : Z := 1024*(X*X)-128*X*(x-b)-32*X+b+4*c+9*Z.of_nat P+14.
Theorem rest_form : 24*X<12*Z.of_nat P+16+4*x -> 15*(12*Z.of_nat P+16+4*x)<=472*X ->
 (exists v,lin3xu2_core.cascade P 0 x=(nil,(P,P,lin3e775_seed.lowStart P x,v))) /\
 restForm=Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P x) /\ 0<restForm.
Proof.
 intros Lo Hi. pose proof (proj1 RA) as Rg. pose proof (proj1 (proj2 RA)) as Ch.
 assert (Ls:lin3e775_seed.lowStart P x<0) by (clear - Lo;unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt,scale;lia).
 pose proof (proj1 Rg) as Big. destruct (lin3zg_restnum.rest_num P b c x RA B0 C0 X0 Lo Hi) as (Fm & Pos).
 split;[|exact (conj (eq_sym Fm) Pos)].
 unfold lin3xu2_core.cascade,lin3e775_law.priceSeek. rewrite (seek_any P _ _ ltac:(lia) Ls). cbn [lin3xu2_fall.later]. rewrite Nat.sub_diag,Nat.add_0_r. eexists. reflexivity.
Qed.
End Rest.
End lin3xy4_rest.
