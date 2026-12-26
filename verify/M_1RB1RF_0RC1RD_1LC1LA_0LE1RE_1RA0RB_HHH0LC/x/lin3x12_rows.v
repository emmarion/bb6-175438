From L3 Require lin3e221_loop lin3e227_upper lin3e27_geo lin3e302_pure lin3e304_many lin3e305_room lin3e38_lvl lin3e39_inst lin3e40_x lin3e41_fin lin3e41_tow lin3e549_bounds lin3e549_gate lin3e555_order lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e83_law lin3e9_unit lin3h16_e511_scale lin3h17_e546_gate lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3h36_four lin3h42_rect lin3h68_price lin3h70_link lin3h70_third lin3i27_grow lin3i27_rect lin3i31_tower lin3i40_inst lin3i40_rows lin3i40_toll lin3i43_rows lin3w08_pow lin3w11_mass lin3w11_rows lin3w11_tests lin3x03_cert lin3x11_root lin3x11_turn lin3x12_line lin3x12_tower lin3x12_v_i40_rows.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e549_gate lin3e39_inst lin3e302_pure lin3e27_geo lin3h16_e511_scale lin3h17_e546_gate lin3h22_values lin3e227_upper lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h32_rows lin3h36_four lin3h42_rect lin3i27_grow lin3i27_rect lin3i31_tower lin3i40_rows lin3i40_toll.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
Local Notation ka := (level 17).
Local Notation d2 := (d3K (level 17) 29 29 0).
Local Notation ds := (dscG (level 17)).
Local Notation bT := (lin3i27_grow.baseT 17 d2 ds).
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR 17 d2 ds j)).
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation massR := lin3w11_mass.massR.
Local Notation m21 := lin3x11_root.m21.
Definition hz (j:nat) : Z := match j with 0%nat => 14123119158 | 1%nat => 3529301519 | 2%nat => 882233034 | 3%nat => 220552485 | 4%nat => 55137758 | 5%nat => 13784414 | 6%nat => 3446100 | 7%nat => 861522 | 8%nat => 215378 | 9%nat => 53842 | 10%nat => 13458 | 11%nat => 3362 | 12%nat => 838 | 13%nat => 207 | 14%nat => 49 | 15%nat => 10 | _ => 0 end.
Definition Hf (j:nat) : nat := Z.to_nat (hz j).
Definition h2x : nat := Z.to_nat 56587284223.
Definition qf (j:nat) : nat := (match j with 0%nat => 1 | 1%nat => 3 | 2%nat => 1 | 3%nat => 2 | 4%nat => 2 | 5%nat => 3 | 6%nat => 0 | 7%nat => 2 | 8%nat => 1 | 9%nat => 1 | 10%nat => 1 | 11%nat => 1 | 12%nat => 1 | 13%nat => 1 | 14%nat => 2 | 15%nat => 0 | _ => 0 end)%nat.
Definition Mf (j:nat) : nat := match j with O => h2x | S i => Hf i end.
Definition Uf (j:nat) : nat := (8+4*Hf j+qf j)%nat.
Definition Kf (j:nat) : nat := (5+2*Hf j)%nat.
Definition U2 : nat := (8+4*h2x+2)%nat.
Definition K2 : nat := (5+2*h2x)%nat.
Definition dt (j:nat) : nat := (thirdDate (Hf j)+qf j)%nat.
Definition dt2 : nat := (thirdDate h2x+2)%nat.
Lemma hz_nn j : 0<=hz j.
Proof. do 16 (destruct j as [|j];[discriminate|]). discriminate. Qed.
Lemma hv j : Z.of_nat (Hf j)=hz j.
Proof. exact (Z2Nat.id _ (hz_nn j)). Qed.
Lemma h2v : Z.of_nat h2x=56587284223.
Proof. apply Z2Nat.id. discriminate. Qed.
Global Opaque Hf h2x.
Local Opaque lin3h22_values.amountAt lamT Z.pow pK.
Lemma K21 : (9<=ka<=26)%nat. Proof. unfold level. lia. Qed.
Lemma K7 : (7<=ka)%nat. Proof. unfold level. lia. Qed.
Lemma ka_val : Z.of_nat ka=21. Proof. reflexivity. Qed.
Lemma pK21 : pK ka=33718356585127. Proof. exact lin3x11_turn.scale21. Qed.
Lemma lim21 Q : (Q<=4*m21+12)%nat -> @lin3h17_e546_gate.rootLimit true ka Q. Proof. exact (lin3x11_root.limit21 Q). Qed.
Definition uz (j:nat) : Z := match j with 0%nat => 56492476641 | 1%nat => 14117206087 | 2%nat => 3528932145 | 3%nat => 882209950 | 4%nat => 220551042 | 5%nat => 55137667 | 6%nat => 13784408 | 7%nat => 3446098 | 8%nat => 861521 | 9%nat => 215377 | 10%nat => 53841 | 11%nat => 13457 | 12%nat => 3361 | 13%nat => 837 | 14%nat => 206 | 15%nat => 48 | _ => 0 end.
Definition kz (j:nat) : Z := match j with 0%nat => 28246238321 | 1%nat => 7058603043 | 2%nat => 1764466073 | 3%nat => 441104975 | 4%nat => 110275521 | 5%nat => 27568833 | 6%nat => 6892205 | 7%nat => 1723049 | 8%nat => 430761 | 9%nat => 107689 | 10%nat => 26921 | 11%nat => 6729 | 12%nat => 1681 | 13%nat => 419 | 14%nat => 103 | 15%nat => 25 | _ => 0 end.
Definition tz (j:nat) : Z := match j with 0%nat => 56492476642 | 1%nat => 14117206088 | 2%nat => 3528932146 | 3%nat => 882209951 | 4%nat => 220551043 | 5%nat => 55137668 | 6%nat => 13784409 | 7%nat => 3446099 | 8%nat => 861522 | 9%nat => 215378 | 10%nat => 53842 | 11%nat => 13458 | 12%nat => 3362 | 13%nat => 838 | 14%nat => 207 | 15%nat => 49 | _ => 0 end.
Definition mz (j:nat) : Z := match j with 0%nat => 56587284223 | 1%nat => 14123119158 | 2%nat => 3529301519 | 3%nat => 882233034 | 4%nat => 220552485 | 5%nat => 55137758 | 6%nat => 13784414 | 7%nat => 3446100 | 8%nat => 861522 | 9%nat => 215378 | 10%nat => 53842 | 11%nat => 13458 | 12%nat => 3362 | 13%nat => 838 | 14%nat => 207 | 15%nat => 49 | _ => 0 end.
Lemma uv j : (j<=15)%nat -> Z.of_nat (Uf j)=uz j.
Proof. intro J. unfold Uf. pose proof (hv j) as E. do 16 (destruct j as [|j];[cbn [hz qf uz] in *;lia|]). exfalso. clear - J. lia. Qed.
Lemma kv j : (j<=15)%nat -> Z.of_nat (Kf j)=kz j.
Proof. intro J. unfold Kf. pose proof (hv j) as E. do 16 (destruct j as [|j];[cbn [hz kz] in *;lia|]). exfalso. clear - J. lia. Qed.
Lemma tv j : (j<=15)%nat -> Z.of_nat (dt j)=tz j.
Proof. intro J. unfold dt,thirdDate. pose proof (hv j) as E. do 16 (destruct j as [|j];[cbn [hz qf tz] in *;lia|]). exfalso. clear - J. lia. Qed.
Lemma mv j : (j<=15)%nat -> Z.of_nat (Mf j)=mz j.
Proof. intro J. destruct j as [|j];[exact h2v|]. cbn [Mf]. rewrite (hv j). do 15 (destruct j as [|j];[reflexivity|]). exfalso. clear - J. lia. Qed.
Lemma u2v : Z.of_nat U2=226349136902.
Proof. unfold U2. pose proof h2v. lia. Qed.
Lemma k2v : Z.of_nat K2=113174568451.
Proof. unfold K2. pose proof h2v. lia. Qed.
Lemma t2v : Z.of_nat dt2=226349136903.
Proof. unfold dt2,thirdDate. pose proof h2v. lia. Qed.
Lemma fits21 j : (j<=14)%nat -> lin3x12_tower.fits Uf Kf j.
Proof. intro J. unfold lin3x12_tower.fits.
 pose proof (uv j ltac:(lia)) as A. pose proof (uv (S j) ltac:(lia)) as B. pose proof (kv j ltac:(lia)) as C. pose proof (kv (S j) ltac:(lia)) as D.
 revert A B C D. generalize (Uf j) (Uf (S j)) (Kf j) (Kf (S j)). intros a b c d.
 do 15 (destruct j as [|j];[cbn [uz kz];clear;intros;lia|]). exfalso. clear - J. lia. Qed.
Lemma ku j : (j<=15)%nat -> (Kf j<=Uf j)%nat.
Proof. intros _. unfold Kf,Uf. lia. Qed.
From L3 Require Import lin3w11_tests lin3w08_pow.
Lemma corn1 : lin3x12_line.cornLT ka 1 14117206087 7058603043 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn2 : lin3x12_line.cornLT ka 2 3528932145 1764466073 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn3 : lin3x12_line.cornLT ka 3 882209950 441104975 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn4 : lin3x12_line.cornLT ka 4 220551042 110275521 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn5 : lin3x12_line.cornLT ka 5 55137667 27568833 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn6 : lin3x12_line.cornLT ka 6 13784408 6892205 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn7 : lin3x12_line.cornLT ka 7 3446098 1723049 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn8 : lin3x12_line.cornLT ka 8 861521 430761 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn9 : lin3x12_line.cornLT ka 9 215377 107689 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn10 : lin3x12_line.cornLT ka 10 53841 26921 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn11 : lin3x12_line.cornLT ka 11 13457 6729 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn12 : lin3x12_line.cornLT ka 12 3361 1681 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn13 : lin3x12_line.cornLT ka 13 837 419 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn14 : lin3x12_line.cornLT ka 14 206 103 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn15 : lin3x12_line.cornLT ka 15 48 25 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma high_two : lin3x12_line.highLT ka 0 226349136903 113174568451 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma high0 : lin3x12_line.highLT ka 1 56492476642 28246238321 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma high1 : lin3x12_line.highLT ka 2 14117206088 7058603044 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma high2 : lin3x12_line.highLT ka 3 3528932146 1764466073 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma high3 : lin3x12_line.highLT ka 4 882209951 441104975 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma high4 : lin3x12_line.highLT ka 5 220551043 110275521 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma high5 : lin3x12_line.highLT ka 6 55137668 27568834 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma high6 : lin3x12_line.highLT ka 7 13784409 6892204 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma high7 : lin3x12_line.highLT ka 8 3446099 1723049 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma back_two : lin3x12_line.highLT ka 0 226349136903 113174568449 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma back0 : lin3x12_line.highLT ka 1 56492476642 28246238319 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma back1 : lin3x12_line.highLT ka 2 14117206088 7058603042 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma back2 : lin3x12_line.highLT ka 3 3528932146 1764466071 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma back3 : lin3x12_line.highLT ka 4 882209951 441104973 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma back4 : lin3x12_line.highLT ka 5 220551043 110275519 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma back5 : lin3x12_line.highLT ka 6 55137668 27568832 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma back6 : lin3x12_line.highLT ka 7 13784409 6892202 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma back7 : lin3x12_line.highLT ka 8 3446099 1723047 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero_two : lin3x12_line.zeroLT ka 0 227878872970 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero0 : lin3x12_line.zeroLT ka 1 56587284222 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero1 : lin3x12_line.zeroLT ka 2 14123119157 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero2 : lin3x12_line.zeroLT ka 3 3529301518 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero3 : lin3x12_line.zeroLT ka 4 882233033 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero4 : lin3x12_line.zeroLT ka 5 220552484 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero5 : lin3x12_line.zeroLT ka 6 55137757 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero6 : lin3x12_line.zeroLT ka 7 13784413 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma zero7 : lin3x12_line.zeroLT ka 8 3446099 33718356585127=true.
Proof. vm_compute. reflexivity. Qed.
Lemma top_two : leS (gU 0 226349136902 113174568451) (1,33718356584494)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma top_three : leS (gU 1 56492476641 28246238321) (1,33718356582606)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma corn21 j : (j<=14)%nat -> lin3x12_line.cornL ka (S j) (Uf (S j)) (Kf (S j)).
Proof.
 intro J.
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 1 _ _ _ _ _ K7 pK21 (uv 1 ltac:(clear;lia)) (kv 1 ltac:(clear;lia)) (ku 1 ltac:(clear;lia)) corn1)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 2 _ _ _ _ _ K7 pK21 (uv 2 ltac:(clear;lia)) (kv 2 ltac:(clear;lia)) (ku 2 ltac:(clear;lia)) corn2)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 3 _ _ _ _ _ K7 pK21 (uv 3 ltac:(clear;lia)) (kv 3 ltac:(clear;lia)) (ku 3 ltac:(clear;lia)) corn3)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 4 _ _ _ _ _ K7 pK21 (uv 4 ltac:(clear;lia)) (kv 4 ltac:(clear;lia)) (ku 4 ltac:(clear;lia)) corn4)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 5 _ _ _ _ _ K7 pK21 (uv 5 ltac:(clear;lia)) (kv 5 ltac:(clear;lia)) (ku 5 ltac:(clear;lia)) corn5)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 6 _ _ _ _ _ K7 pK21 (uv 6 ltac:(clear;lia)) (kv 6 ltac:(clear;lia)) (ku 6 ltac:(clear;lia)) corn6)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 7 _ _ _ _ _ K7 pK21 (uv 7 ltac:(clear;lia)) (kv 7 ltac:(clear;lia)) (ku 7 ltac:(clear;lia)) corn7)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 8 _ _ _ _ _ K7 pK21 (uv 8 ltac:(clear;lia)) (kv 8 ltac:(clear;lia)) (ku 8 ltac:(clear;lia)) corn8)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 9 _ _ _ _ _ K7 pK21 (uv 9 ltac:(clear;lia)) (kv 9 ltac:(clear;lia)) (ku 9 ltac:(clear;lia)) corn9)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 10 _ _ _ _ _ K7 pK21 (uv 10 ltac:(clear;lia)) (kv 10 ltac:(clear;lia)) (ku 10 ltac:(clear;lia)) corn10)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 11 _ _ _ _ _ K7 pK21 (uv 11 ltac:(clear;lia)) (kv 11 ltac:(clear;lia)) (ku 11 ltac:(clear;lia)) corn11)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 12 _ _ _ _ _ K7 pK21 (uv 12 ltac:(clear;lia)) (kv 12 ltac:(clear;lia)) (ku 12 ltac:(clear;lia)) corn12)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 13 _ _ _ _ _ K7 pK21 (uv 13 ltac:(clear;lia)) (kv 13 ltac:(clear;lia)) (ku 13 ltac:(clear;lia)) corn13)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 14 _ _ _ _ _ K7 pK21 (uv 14 ltac:(clear;lia)) (kv 14 ltac:(clear;lia)) (ku 14 ltac:(clear;lia)) corn14)|].
 destruct j as [|j];[exact (lin3x12_line.corn_testL ka 15 _ _ _ _ _ K7 pK21 (uv 15 ltac:(clear;lia)) (kv 15 ltac:(clear;lia)) (ku 15 ltac:(clear;lia)) corn15)|].
 exfalso. clear - J. lia.
Qed.
Lemma half_z (n:nat) a : Z.of_nat n=a -> Z.of_nat (n/2)=a/2. Proof. intros <-. exact (Nat2Z.inj_div n 2). Qed.
Lemma half_z2 (n:nat) a b : Z.of_nat n=a -> a/2-2=b -> 0<=b -> Z.of_nat (n/2-2)=b.
Proof. intros E <- P. pose proof (half_z n a E) as H. rewrite <-H in *. lia. Qed.
Lemma half_le2 n : (n/2-2<=n)%nat. Proof. pose proof (lin3w11_rows.half_le n). lia. Qed.
Lemma high21 j : (j<=7)%nat -> lin3x12_line.highL ka (S j) (dt j) (dt j/2).
Proof.
 intro J.
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 1 _ _ _ _ _ K7 pK21 (tv 0 ltac:(clear;lia)) (half_z _ _ (tv 0 ltac:(clear;lia))) (lin3w11_rows.half_le _) high0)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 2 _ _ _ _ _ K7 pK21 (tv 1 ltac:(clear;lia)) (half_z _ _ (tv 1 ltac:(clear;lia))) (lin3w11_rows.half_le _) high1)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 3 _ _ _ _ _ K7 pK21 (tv 2 ltac:(clear;lia)) (half_z _ _ (tv 2 ltac:(clear;lia))) (lin3w11_rows.half_le _) high2)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 4 _ _ _ _ _ K7 pK21 (tv 3 ltac:(clear;lia)) (half_z _ _ (tv 3 ltac:(clear;lia))) (lin3w11_rows.half_le _) high3)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 5 _ _ _ _ _ K7 pK21 (tv 4 ltac:(clear;lia)) (half_z _ _ (tv 4 ltac:(clear;lia))) (lin3w11_rows.half_le _) high4)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 6 _ _ _ _ _ K7 pK21 (tv 5 ltac:(clear;lia)) (half_z _ _ (tv 5 ltac:(clear;lia))) (lin3w11_rows.half_le _) high5)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 7 _ _ _ _ _ K7 pK21 (tv 6 ltac:(clear;lia)) (half_z _ _ (tv 6 ltac:(clear;lia))) (lin3w11_rows.half_le _) high6)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 8 _ _ _ _ _ K7 pK21 (tv 7 ltac:(clear;lia)) (half_z _ _ (tv 7 ltac:(clear;lia))) (lin3w11_rows.half_le _) high7)|].
 exfalso. clear - J. lia.
Qed.
Lemma back21 j : (j<=7)%nat -> lin3x12_line.highL ka (S j) (dt j) (dt j/2-2).
Proof.
 intro J.
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 1 _ _ _ 28246238319 _ K7 pK21 (tv 0 ltac:(clear;lia)) (half_z2 _ _ 28246238319 (tv 0 ltac:(clear;lia)) eq_refl ltac:(discriminate)) (half_le2 _) back0)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 2 _ _ _ 7058603042 _ K7 pK21 (tv 1 ltac:(clear;lia)) (half_z2 _ _ 7058603042 (tv 1 ltac:(clear;lia)) eq_refl ltac:(discriminate)) (half_le2 _) back1)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 3 _ _ _ 1764466071 _ K7 pK21 (tv 2 ltac:(clear;lia)) (half_z2 _ _ 1764466071 (tv 2 ltac:(clear;lia)) eq_refl ltac:(discriminate)) (half_le2 _) back2)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 4 _ _ _ 441104973 _ K7 pK21 (tv 3 ltac:(clear;lia)) (half_z2 _ _ 441104973 (tv 3 ltac:(clear;lia)) eq_refl ltac:(discriminate)) (half_le2 _) back3)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 5 _ _ _ 110275519 _ K7 pK21 (tv 4 ltac:(clear;lia)) (half_z2 _ _ 110275519 (tv 4 ltac:(clear;lia)) eq_refl ltac:(discriminate)) (half_le2 _) back4)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 6 _ _ _ 27568832 _ K7 pK21 (tv 5 ltac:(clear;lia)) (half_z2 _ _ 27568832 (tv 5 ltac:(clear;lia)) eq_refl ltac:(discriminate)) (half_le2 _) back5)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 7 _ _ _ 6892202 _ K7 pK21 (tv 6 ltac:(clear;lia)) (half_z2 _ _ 6892202 (tv 6 ltac:(clear;lia)) eq_refl ltac:(discriminate)) (half_le2 _) back6)|].
 destruct j as [|j];[exact (lin3x12_line.high_testL ka 8 _ _ _ 1723047 _ K7 pK21 (tv 7 ltac:(clear;lia)) (half_z2 _ _ 1723047 (tv 7 ltac:(clear;lia)) eq_refl ltac:(discriminate)) (half_le2 _) back7)|].
 exfalso. clear - J. lia.
Qed.
Lemma zero21 j : (j<=7)%nat -> lin3x12_line.zeroL ka (S j) (Mf j-1).
Proof.
 intro J.
 destruct j as [|j];[apply (lin3x12_line.zero_testL ka 1 _ 56587284222 _ K7 pK21);[pose proof (mv 0 ltac:(clear;lia)) as E;cbn [mz] in E;revert E;generalize (Mf 0);clear;intros;lia|exact zero0]|].
 destruct j as [|j];[apply (lin3x12_line.zero_testL ka 2 _ 14123119157 _ K7 pK21);[pose proof (mv 1 ltac:(clear;lia)) as E;cbn [mz] in E;revert E;generalize (Mf 1);clear;intros;lia|exact zero1]|].
 destruct j as [|j];[apply (lin3x12_line.zero_testL ka 3 _ 3529301518 _ K7 pK21);[pose proof (mv 2 ltac:(clear;lia)) as E;cbn [mz] in E;revert E;generalize (Mf 2);clear;intros;lia|exact zero2]|].
 destruct j as [|j];[apply (lin3x12_line.zero_testL ka 4 _ 882233033 _ K7 pK21);[pose proof (mv 3 ltac:(clear;lia)) as E;cbn [mz] in E;revert E;generalize (Mf 3);clear;intros;lia|exact zero3]|].
 destruct j as [|j];[apply (lin3x12_line.zero_testL ka 5 _ 220552484 _ K7 pK21);[pose proof (mv 4 ltac:(clear;lia)) as E;cbn [mz] in E;revert E;generalize (Mf 4);clear;intros;lia|exact zero4]|].
 destruct j as [|j];[apply (lin3x12_line.zero_testL ka 6 _ 55137757 _ K7 pK21);[pose proof (mv 5 ltac:(clear;lia)) as E;cbn [mz] in E;revert E;generalize (Mf 5);clear;intros;lia|exact zero5]|].
 destruct j as [|j];[apply (lin3x12_line.zero_testL ka 7 _ 13784413 _ K7 pK21);[pose proof (mv 6 ltac:(clear;lia)) as E;cbn [mz] in E;revert E;generalize (Mf 6);clear;intros;lia|exact zero6]|].
 destruct j as [|j];[apply (lin3x12_line.zero_testL ka 8 _ 3446099 _ K7 pK21);[pose proof (mv 7 ltac:(clear;lia)) as E;cbn [mz] in E;revert E;generalize (Mf 7);clear;intros;lia|exact zero7]|].
 exfalso. clear - J. lia.
Qed.
Lemma test_two21 : priceTest lam3 (threshold ka 1) (lam3^Z.of_nat U2*BL ka) K2.
Proof.
 apply (two_test ka U2 K2 33718356584494 K7);[unfold K2,U2;clear;lia|discriminate|rewrite pK21,ka_val;discriminate|]. rewrite lam3_T.
 exact (leS_bounds _ _ _ _ (gU_ok 0 U2 K2 _ _ ltac:(unfold K2,U2;clear;lia) u2v k2v) (LB_two 33718356584494 ltac:(discriminate)) top_two).
Qed.
Theorem rect_two21 : rowRect (d3K ka 17 17 0) (W2 ka) (fun u=>am ka u) U2 K2.
Proof.
 apply (lin3x12_v_i40_rows.two_rectU ka 29 U2 K2 K21 ltac:(clear;lia) lin3x03_cert.twentyone_cert);[|unfold K2,U2;clear;lia|exact test_two21].
 intros u Hu. apply lim21. unfold lin3e549_bounds.callDate. pose proof lin3x11_root.m21_val as M. pose proof u2v as V. revert Hu M V. generalize m21 U2. clear. intros. lia.
Qed.
Lemma test_three21 : priceTest (lamT 2) (threshold ka 2) (lamT 2^Z.of_nat (Uf 0)*TBL ka) (Kf 0).
Proof.
 apply (three_test ka (Uf 0) (Kf 0) 33718356582606 K7);[exact (ku 0 ltac:(clear;lia))|discriminate|rewrite pK21,ka_val;discriminate|].
 exact (leS_bounds _ _ _ _ (gU_ok 1 (Uf 0) (Kf 0) _ _ (ku 0 ltac:(clear;lia)) (uv 0 ltac:(clear;lia)) (kv 0 ltac:(clear;lia))) (LB_two 33718356582606 ltac:(discriminate)) top_three).
Qed.
Theorem rect_three21 : rowRect (e4 ka 0) (W4 ka (lin3h30_ladder.coefAt 4 1)) (childClock (d3K ka 17 17 0) (am ka 0)) (Uf 0) (Kf 0).
Proof.
 pose proof u2v as A. pose proof k2v as B. pose proof (uv 0 ltac:(clear;lia)) as C. pose proof (kv 0 ltac:(clear;lia)) as D. cbn [uz kz] in C,D.
 apply (lin3x12_v_i40_rows.three_clockP ka 0 U2 K2 (Uf 0) (Kf 0) K21 lin3x03_cert.lifts_twentyone rect_two21);[..|exact test_three21];
  revert A B C D;generalize U2 K2 (Uf 0) (Kf 0);clear;intros;lia.
Qed.
Definition tower21 := lin3x12_tower.line_tower ka Uf Kf 14 K21 ltac:(lia) rect_three21 fits21 corn21.
Definition rowW (j:nat) : Z := match j with O => TBL ka | S i => WG ka i end.
Theorem rects21 j : (j<=15)%nat -> rowRect (ds j) (rowW j) (xs j) (Uf j) (Kf j).
Proof.
 intro J. destruct j as [|i].
 - unfold rowW. rewrite <-unit_three. exact (lin3i40_inst.rect_low3 17 29 29 0 _ _ _ rect_three21).
 - exact (rect_lowW 17 29 29 0 (fun i=>Uf (S i)) (fun i=>Kf (S i)) i (tower21 i ltac:(clear - J;lia))).
Qed.
Theorem rect_two21d : rowRect d2 (W2 ka) (fun u:nat=>@lin3h22_values.amountAt true ka u) U2 K2.
Proof. exact (lin3i40_inst.rect_kc ka 17 17 0 29 29 0 _ _ _ _ rect_two21). Qed.
Lemma coords j : dlam (ds j)=lamT (S (S j)) /\ dkap (ds j)=kapT ka (S (S j)) /\ dP (ds j)=PL ka (S (S (S j))).
Proof. destruct j as [|i];[exact (lin3i43_rows.coordS0 ka)|exact (lin3i43_rows.coordSS ka i)]. Qed.
Lemma row_mass j : 16336*rowW j=massR ka (S j).
Proof. destruct j as [|i];[exact (lin3x12_line.line_three ka K7)|exact (lin3x12_line.line_mass ka i K7)]. Qed.
Lemma row_base j : (j<=15)%nat -> vL (lamT (S (S j))) (kapT ka (S (S j))) (bT j)=rowW j.
Proof.
 intro J. pose proof (base_mass _ _ _ _ _ (rects21 j J)) as M. destruct (coords j) as (El & Ek & _). rewrite El,Ek in M.
 rewrite (lin3i27_grow.baseT_low 17 d2 ds j). exact M.
Qed.
Lemma base_two21 : vL lam3 (kap3K ka) (am ka 0)=BL ka.
Proof.
 assert (S2:(ka+7<=@lin3h16_e511_scale.spanT true 2)%nat) by (change (@lin3h16_e511_scale.spanT true 2) with 34%nat;unfold level;clear;lia).
 rewrite (lin3h70_link.amount_price true ka 0 K7 S2).
 - change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l.
 - apply lim21. unfold lin3e549_bounds.callDate. clear. lia.
Qed.
Theorem first21 j : (j<=7)%nat -> 16*(lamT (S (S j))*4^Z.of_nat (PL ka (S (S (S j)))))<=gainAt (lamT (S (S j))) (dt j) (dt j/2-2)*rowW j.
Proof. intro J. exact (lin3x12_line.high_line ka (S j) _ _ _ K7 (row_mass j) (back21 j J)). Qed.
Theorem tolls21 j : (j<=7)%nat -> tollL (dP (ds j))<=rowPrice (ds j) (bT j) (dt j).
Proof.
 intro J. pose proof (lin3x12_line.high_line ka (S j) _ _ _ K7 (row_mass j) (high21 j J)) as H.
 pose proof (row_base j ltac:(clear - J;lia)) as B. destruct (coords j) as (El & Ek & Ep).
 destruct j as [|i].
 - exact (tollrow3 ka 0 _ (dt 0) K7 B H).
 - rewrite <-El,<-Ek in B. exact (tollrowT ka i _ (dt (S i)) (WG ka i) K7 B H).
Qed.
Theorem first_two21 : 16*(lamT 1*4^Z.of_nat (PL ka 2))<=gainAt (lamT 1) dt2 (dt2/2-2)*BL ka.
Proof.
 apply (lin3x12_line.high_line ka 0 _ _ _ K7 (lin3x12_line.line_two ka K7)).
 exact (lin3x12_line.high_testL ka 0 _ _ _ 113174568449 _ K7 pK21 t2v (half_z2 _ _ 113174568449 t2v eq_refl ltac:(discriminate)) (half_le2 _) back_two).
Qed.
Theorem toll_two21 : tollL (dP d2)<=rowPrice d2 (am ka 0) dt2.
Proof.
 apply (tollrow2 ka 29 29 0 (am ka 0) dt2 K7 base_two21).
 pose proof (lin3x12_line.high_line ka 0 dt2 (dt2/2) _ K7 (lin3x12_line.line_two ka K7)
  (lin3x12_line.high_testL ka 0 _ _ _ _ _ K7 pK21 t2v (half_z _ _ t2v) (lin3w11_rows.half_le _) high_two)) as H.
 unfold lin3e305_room.row_scale. rewrite lam3_T. exact H.
Qed.
Theorem under21 j : (j<=7)%nat -> valueAt (ds j) (bT j) (Mf j-1) 0<=APz (dP (ds j)).
Proof.
 intro J. pose proof (rects21 j ltac:(clear - J;lia)) as (D & _). destruct (coords j) as (El & Ek & Ep).
 exact (lin3x12_line.zero_line ka (S j) (ds j) _ _ (rowW j) K7 D El Ek Ep (row_base j ltac:(clear - J;lia)) (row_mass j) (zero21 j J)).
Qed.
Theorem under_two21 : valueAt d2 (am ka 0) m21 0<=APz (dP d2).
Proof.
 pose proof rect_two21d as (D & _). destruct (lin3i43_rows.coord2 ka 29 29 0) as (El & Ek & Ep).
 pose proof base_two21 as B. rewrite lam3_T,(kap3K_T ka) in B.
 exact (lin3x12_line.zero_line ka 0 d2 _ _ (BL ka) K7 D El Ek Ep B (lin3x12_line.line_two ka K7)
  (lin3x12_line.zero_testL ka 0 m21 _ _ K7 pK21 lin3x11_root.m21_val zero_two)).
Qed.
