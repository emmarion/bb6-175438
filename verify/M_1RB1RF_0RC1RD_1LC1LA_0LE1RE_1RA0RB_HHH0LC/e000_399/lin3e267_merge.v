From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk lin3e19_can lin3e22_climb lin3e28_merge lin3e35_hcr lin3e37_winc lin3e38_sz lin3e38_lvl lin3e38_win.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e267_words lin3e267_law lin3e267_small lin3e267_landing.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Merge5.
Variable ka:nat.
Hypothesis Hk : (3<=ka)%nat.
Let P5:=PL ka 4.
Let k:=(ka-3)%nat.
Let v:=p4 k.
Let h:=(ka+11)%nat.
Let HR5 : RegSz P5. Proof. exact (regPL ka 4 Hk). Qed.
Let scale5 : 4^Z.of_nat ka=64*Z.of_N v.
Proof.
 unfold v. rewrite N2Z.inj_pow,nat_N_Z. change (Z.of_N 4) with 4.
 replace (Z.of_nat ka) with (3+Z.of_nat k) by (unfold k;lia).
 rewrite Z.pow_add_r by lia. reflexivity.
Qed.
Let v5_ge : 1<=Z.of_N v. Proof. unfold v. pose proof (p4_pos k). lia. Qed.
Local Opaque PL.
Theorem mwin5_K :
 mwin false P5 h h (shortDm ka h 2)=true.
Proof.
 pose proof (P5_ka ka Hk) as HP5. pose proof (P5_u ka Hk) as EP.
 fold P5 in HP5,EP. pose proof scale5 as Eu. pose proof v5_ge as Hv.
 assert (Ek:h=S (k+13)) by (unfold h,k;lia).
 pose proof (xm5_Tv k) as ETx. pose proof (shift5_Tv k) as ET4. fold v in ETx,ET4.
 assert (EMn:p4 (S (S h))=(4294967296*v)%N).
 { rewrite Ek,(pw3 k 13). change (p4 13) with 67108864%N. fold v. lia. }
 assert (Ejw:p4 h=(268435456*v)%N).
 { rewrite Ek,(pw k 13). change (p4 13) with 67108864%N. fold v. lia. }
 assert (EMz:4^Z.of_nat (S (S h))=4294967296*Z.of_N v).
 { apply (f_equal Z.of_N) in EMn. rewrite N2Z.inj_pow,nat_N_Z in EMn.
   change (Z.of_N 4) with 4 in EMn. lia. }
 set (xm:=Tv (xm5 k)) in *.
 assert (Hxm:(3*xm=163840000*v+517340)%N) by exact ETx.
 assert (Edm: (-(4*target ka 2+20)) mod 4^Z.of_nat (S (S h))=4294967296*Z.of_N v-Z.of_N xm).
 { rewrite EMz.
   pose proof (lK_Z ka ltac:(lia)) as L. rewrite Eu in L.
   replace (-(4*target ka 2+20)) with
     (4294967296*Z.of_N v-Z.of_N xm+(-1)*(4294967296*Z.of_N v))
      by (cbn [target];clear - L Hxm;lia).
   rewrite Z_mod_plus_full. apply Z.mod_small. clear - Hxm Hv. lia. }
 unfold shortDm.
  rewrite Edm.
  assert (Edn : Z.to_N (4294967296 * Z.of_N v - Z.of_N xm) = (4294967296 * v - xm)%N) by lia.
  rewrite Edn.
  assert (HPv : Z.of_nat P5 <= 251222 * Z.of_N v) by lia.
  assert (G4 : (4 * N.of_nat (2 * P5 + 1) + 7 <= p4 h)%N) by (rewrite Ejw; lia).
  assert (Gd4 : ((4294967296 * v - xm) mod 4 = 0)%N).
  { pose proof (Tv_mod4 (xm5 k)) as Hm4. fold xm in Hm4.
    pose proof (N.div_mod xm 4 ltac:(lia)) as DM. rewrite Hm4 in DM.
    replace (4294967296 * v - xm)%N with ((1073741824 * v - xm / 4) * 4)%N by (clear - DM Hxm Hv; lia). apply N.Div0.mod_mul. }
  assert (Gd0 : (4294967296 * v - xm)%N <> 0%N) by (clear - Hxm Hv; lia).
  assert (Gx : ((p4 (S (S h)) - (4294967296 * v - xm)) mod p4 (S (S h)) = xm)%N).
  { rewrite EMn. replace (4294967296 * v - (4294967296 * v - xm))%N with xm by (clear - Hxm Hv; lia). apply N.mod_small. clear - Hxm Hv. lia. }
  assert (Gl : length (xm5 k) = S h) by (rewrite xm5_len; unfold h, k; clear - Hk; lia).
  assert (Gs : (xm + 4 * N.of_nat (S P5) + 7 <= p4 (S (S h)))%N) by (rewrite EMn; clear - Hxm HPv Hv; lia).
  assert (Glt : (xm < p4 h)%N) by (rewrite Ejw; clear - Hxm Hv; lia).
  assert (G44 : (4 * xm = Tv (shift5 k))%N) by (clear - Hxm ET4; lia).
  assert (Gl4 : length (shift5 k) = (h + 1)%nat) by (rewrite shift5_len; unfold h, k; clear - Hk; lia).
  exact (mwinF_word P5 h h _ (xm5 k) (shift5 k) ltac:(unfold h; clear; lia) ltac:(clear; lia) ltac:(unfold h; clear - HP5; lia) G4 Gd4 Gd0 Gx (xm5_NF k) Gl (xm5_ok k) Gs Glt G44
           (shift5_NF k) Gl4 (shift5_ok k)).
Qed.
End Merge5.
