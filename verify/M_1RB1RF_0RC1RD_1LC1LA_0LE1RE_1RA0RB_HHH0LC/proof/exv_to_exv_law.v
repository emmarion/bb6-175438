(* 1 former file, as a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf e306_to_e534_residue e311_to_e525_entry
 e37_to_e127_toti e39_to_e311_floor e39_to_w48_pow e83_to_e105_model e89_to_e701_range.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3exv_law.
(* The recursion of the rows as one factored identity, on numbers only.
     l = growth of a row, m = l (4l-3) (so the next row's growth is m^2), X = 4^P of the row, V = (l-1) x + kap the mass of a value x.
   At visit 4t on an ordinary row or 4t-1 on the root, take marker
   2t. The next row's marker zero at visit t-3 satisfies
     m^3 * V' = Sp l * Gr l X * V       (exact, lin3exv_rows.four_exact)
   Dividing a mass by its price coefficient and row width, its
   value grows by a factor between three and four. *)
Import lin3e27_geo lin3e302_positive.
Definition mm (l:Z) : Z := l*muL l.
Notation Sp := lin3e302_slope.spread.
Notation Gr := pairGain.
Lemma next_square l : lamNext l=mm l*mm l. Proof. unfold lamNext,mm. ring. Qed.

(* Each offset is at most one eighth of the width, measured in
   units of the price. Pay it once on each side of the link.
   No comparison between m and X is necessary. *)
Lemma price_band l X x y a b :
 let m:=mm l in let Y:=65536*X^3 in
 2<=l -> 1<=X -> 0<=8*a<=(l-1)*X -> 0<=8*b<=(m*m-1)*(Y*X) ->
 0<=(l-1)*x+a ->
 m^3*((m*m-1)*y+b)=Sp l*Gr l X*((l-1)*x+a) ->
 Y*(24*x-X)<=8*y<=Y*(32*x+4*X).
Proof.
 intros m Y L P A B V E.
 destruct (gain_band l X L P) as [Lo Hi]. fold (mm l) m Y in Lo,Hi.
 pose proof (spread_mm l) as S. fold (mm l) m in S.
 assert (M:10<=m) by (unfold m,mm,muL;nia).
 pose proof (proj1 (spread_size l L)) as T.
 set (z:=Sp l*((l-1)*x+a)).
 assert (Z0:0<=z) by (apply Z.mul_nonneg_nonneg;assumption).
 assert (Zb:(m*m-1)*(8*x)<=8*z<=(m*m-1)*(8*x+X)).
 { rewrite <-S. unfold z. pose proof (Z.mul_le_mono_nonneg_l _ _ _ T (proj1 A)).
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ T (proj2 A)). lia. }
 replace (Sp l*Gr l X*((l-1)*x+a)) with (Gr l X*z) in E by (unfold z;ring).
 assert (H:0<=Y) by (unfold Y;apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]).
 assert (U:0<m^3) by (apply Z.pow_pos_nonneg;lia).
 assert (R:0<m^3*(m*m-1)) by (apply Z.mul_pos_pos;[lia|clear - M;nia]).
 split;apply (proj2 (Z.mul_le_mono_pos_l _ _ _ R)).
 - pose proof (Z.mul_le_mono_nonneg_r _ _ _ Z0 Lo).
   pose proof (Z.mul_le_mono_nonneg_l _ _ (3*Y*m^3) ltac:(apply Z.mul_nonneg_nonneg;lia) (proj1 Zb)).
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ U) (proj2 B)). lia.
 - pose proof (Z.mul_le_mono_nonneg_r _ _ _ Z0 Hi).
   pose proof (Z.mul_le_mono_nonneg_l _ _ (4*Y*m^3) ltac:(apply Z.mul_nonneg_nonneg;lia) (proj2 Zb)).
   pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ U) (proj1 B)). lia.
Qed.
End lin3exv_law.
